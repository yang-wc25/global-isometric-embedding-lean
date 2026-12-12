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

/- Check the unchanged metric row, demand and projection proofs without
the pending elected material data. This isolated branch is not for merging. -/
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpectralLemmas
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open Set Module Function Filter Bundle Manifold Matrix MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open CriticalEmbedding.Coefficients.Continuation
open Endpoint Convergence Convergence.Smoothing NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference Installation
open Installation.NativeAccelerationJets Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open NativeStress NativeStress.ElectedRows NativeStress.ElectedRows.PacketColumns
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise TensorProduct Bundle MeasureTheory

private theorem spectral_register_speed
    {E V P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace P] [ChartedSpace E P]
    [T2Space P] [IsManifold 𝓘(ℝ,E) ∞ P]
    {c x : P} (hx : x ∈ (extChartAt 𝓘(ℝ,E) c).source) (g : P → V)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ g) (v : E) :
    fderiv ℝ (g ∘ (extChartAt 𝓘(ℝ,E) c).symm) (extChartAt 𝓘(ℝ,E) c x) v =
      mvfderiv 𝓘(ℝ,E) g x ((chart_tangent_equiv hx).choose.symm v) := by
  let e := extChartAt 𝓘(ℝ,E) c
  let T := (chart_tangent_equiv hx).choose
  have diff : DifferentiableAt ℝ (g ∘ e.symm) (e x) :=
    (((hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ,E)) c).mem_nhds (e.map_source hx))).differentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e x :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hx)
  have repr : (g ∘ e.symm) ∘ e =ᶠ[𝓝 x] g :=
    Filter.mem_of_superset (extChartAt_source_mem_nhds' hx) fun y hy => congrArg g (e.left_inv hy)
  have chain : mvfderiv 𝓘(ℝ,E) g x =
      (fderiv ℝ (g ∘ e.symm) (e x)).comp (mvfderiv 𝓘(ℝ,E) e x) := by
    have same : mvfderiv 𝓘(ℝ,E) ((g ∘ e.symm) ∘ e) x = mvfderiv 𝓘(ℝ,E) g x := by
      apply ContinuousLinearMap.ext
      intro w
      exact DFunLike.congr_fun (repr.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,V))) w
    rw [←same,mvfderiv_comp x diff.mdifferentiableAt he,mvfderiv_eq_fderiv] <;> rfl
  have tangent : mvfderiv 𝓘(ℝ,E) e x (T.symm v) = v :=
    (DFunLike.congr_fun (chart_tangent_equiv hx).choose_spec.symm (T.symm v)).trans (T.apply_symm_apply v)
  rw [chain,ContinuousLinearMap.comp_apply,tangent]

private theorem nominalAngularLine
    {X A Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X × A × ℝ → Y) (read : Y →L[ℝ] ℝ) (u : X) (a «ω» : A) (t : ℝ)
    (dF : DifferentiableAt ℝ F (u,a,t)) :
    HasDerivAt (fun h : ℝ => read (F (u,a+h • «ω»,t)))
      (read (fderiv ℝ F (u,a,t) (0,«ω»,0))) 0 := by
  let arc := fun h : ℝ => a+h • «ω»
  have speed : HasDerivAt arc «ω» 0 := by
    simpa only [arc,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const «ω»).const_add a
  have ins := (hasFDerivAt_const (𝕜 := ℝ) u a).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const (𝕜 := ℝ) t a))
  have tangent := dF.hasFDerivAt.comp a ins
  let J := (ContinuousLinearMap.inr ℝ X (A × ℝ)).comp (ContinuousLinearMap.inl ℝ A ℝ)
  have atZero : HasFDerivAt (fun b => F (u,b,t)) ((fderiv ℝ F (u,a,t)).comp J) (arc 0) := by
    rw [show arc 0 = a by simp [arc]]
    exact tangent
  exact read.hasFDerivAt.comp_hasDerivAt 0 (atZero.comp_hasDerivAt 0 speed)


section UnitKernelTransport

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev spectralMapSeminorm (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : SeminormedAddCommGroup (V →L[ℝ] W) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := W)

private abbrev spectralMapNorm (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (V →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := W)

private abbrev spectralMapSpace (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (V →L[ℝ] W) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := V) (F := W)

attribute [local instance 2300] spectralMapNorm spectralMapSeminorm spectralMapSpace

private abbrev spectralMapOpNorm (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : Norm (V →L[ℝ] W) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := V) (F := W)

attribute [local instance 2300] spectralMapOpNorm

private abbrev spectralDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] spectralDualSeminorm

private abbrev spectralFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev spectralFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] spectralFormNorm spectralFormSeminorm

private abbrev spectralFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] spectralFormSpace

private abbrev spectralInsertionNorm (V S W : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    Norm ((V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] S →L[ℝ] W) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂:=RingHom.id ℝ)
    (E:=V →L[ℝ] V →L[ℝ] ℝ) (F:=S →L[ℝ] W)

attribute [local instance 2400] spectralInsertionNorm

private theorem spectralJetSmulNorm {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {k : ℕ} {g : V → W} {x : V} (hg : ContDiffAt ℝ k g x) (c : ℝ) :
    ‖iteratedFDeriv ℝ k (c • g) x‖ = |c| * ‖iteratedFDeriv ℝ k g x‖ := by
  rw [iteratedFDeriv_const_smul_apply hg,norm_smul,Real.norm_eq_abs]

private theorem spectralPostSmooth {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {U : Set E}
    (L : F →L[ℝ] G) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (L ∘ f) U := L.contDiff.comp_contDiffOn hf
set_option maxHeartbeats 2400000

variable {S₁ N₁ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁]
  [FiniteDimensional ℝ S₁] [NormedAddCommGroup N₁] [InnerProductSpace ℝ N₁] [FiniteDimensional ℝ N₁]

/-- A single perturbation radius stays in the open set of surjective shapes
on the whole compact family. It also applies when that family is empty. -/
theorem compact_full_row_rank_radius (K : Set (S₁→L[ℝ] N₁)) (compact : IsCompact K)
    (onto : ∀ C∈K,Surjective C) :
    ∃ δ₁>0,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ → Surjective F := by
  classical
  let U : Set (S₁→L[ℝ] N₁) := {F | Surjective F}
  have opened : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have patch (i : K) : ∃ r>0,Metric.ball i.val r⊆U := Metric.mem_nhds_iff.mp
    (opened.mem_nhds (show i.val∈U from onto _ i.property))
  choose radius positive within using patch
  let balls (i : K) := Metric.ball i.val (radius i/2)
  have cover : K⊆⋃ i : K,balls i := by
    intro C hC
    exact mem_iUnion.mpr ⟨⟨C,hC⟩,Metric.mem_ball_self (half_pos (positive _))⟩
  obtain ⟨I,sub⟩ := compact.elim_finite_subcover balls (fun _ => Metric.isOpen_ball) cover
  obtain ⟨δ₁,hδ,small⟩ := positive_floor_on_finset (fun i => radius i/2)
    (fun i => half_pos (positive i)) I
  refine ⟨δ₁,hδ,?_⟩
  intro C hC F close
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (sub hC)
  apply within i
  apply Metric.mem_ball.mpr
  calc
    dist F i.val ≤ dist F C+dist C i.val := dist_triangle _ _ _
    _ < radius i/2+radius i/2 :=
      add_lt_add_of_le_of_lt ((show dist F C≤δ₁ by simpa only [dist_eq_norm] using close).trans
        (small i hi)) (Metric.mem_ball.mp mem)
    _ = radius i := add_halves _


/-- The two linear operators that act on an arbitrary full stress demand.
The first gives the actual row coefficient. The second restricts the same
demand to the weighted kernel projection. -/
def completeMeanReaders (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (F : S₁→L[ℝ] N₁) :
    (StrongDual ℝ S₁→L[ℝ] StrongDual ℝ N₁) × (StrongDual ℝ S₁→L[ℝ] StrongDual ℝ S₁) :=
  ((ContinuousLinearMap.compL ℝ N₁ S₁ ℝ).flip (metricRowRightInverse metric F),
   (ContinuousLinearMap.compL ℝ S₁ S₁ ℝ).flip (metricKernelProjection metric F))

theorem completeMeanReaders_apply (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (F : S₁→L[ℝ] N₁) (demand : StrongDual ℝ S₁) :
    (completeMeanReaders metric F).1 demand=metricRowCoefficient metric F demand ∧
    (completeMeanReaders metric F).2 demand=demand.comp (metricKernelProjection metric F) :=
  ⟨rfl,rfl⟩

/-- The unscaled coefficient and the residual demand on the kernel add to
the original full demand on each stress, including those outside the kernel. -/
theorem completeMeanReaders_decompose (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (F : S₁→L[ℝ] N₁) (demand : StrongDual ℝ S₁) (Q : S₁) :
    (completeMeanReaders metric F).1 demand (F Q) +
      (completeMeanReaders metric F).2 demand Q=demand Q := by
  change demand (metricRowRightInverse metric F (F Q))+
    demand (Q-metricRowRightInverse metric F (F Q))=demand Q
  rw [map_sub]
  abel

/-- Part of the same full demand carried by the rows, pulled back to the
whole stress space. -/
def fullRowDemand (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (F : S₁→L[ℝ] N₁)
    (demand : StrongDual ℝ S₁) : StrongDual ℝ S₁ :=
  (metricRowCoefficient metric F demand).comp F

/-- Part of that demand evaluated on the actual weighted kernel projection. -/
def fullKernelDemand (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (F : S₁→L[ℝ] N₁)
    (demand : StrongDual ℝ S₁) : StrongDual ℝ S₁ :=
  demand.comp (metricKernelProjection metric F)

theorem fullDemandParts_sum (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (F : S₁→L[ℝ] N₁) (demand : StrongDual ℝ S₁) :
    fullRowDemand metric F demand+fullKernelDemand metric F demand=demand := by
  ext Q
  exact completeMeanReaders_decompose metric F demand Q

/-- The two pieces are exact on the full row and on its kernel. The row
piece gives the identical coefficient of the normal position. -/
theorem fullDemandParts_exact (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (F : S₁→L[ℝ] N₁)
    (onto : Surjective F) (demand : StrongDual ℝ S₁) :
    fullRowDemand metric F demand+fullKernelDemand metric F demand=demand ∧
    (∀ Q∈F.ker,fullRowDemand metric F demand Q=0 ∧ fullKernelDemand metric F demand Q=demand Q) ∧
    metricRowCoefficient metric F (fullRowDemand metric F demand)=metricRowCoefficient metric F demand ∧
    metricRowCoefficient metric F (fullKernelDemand metric F demand)=0 := by
  let R := metricRowRightInverse metric F
  have right : Function.RightInverse R F := metricRowRightInverse_rightInverse metric positive F onto
  refine ⟨fullDemandParts_sum metric F demand,?_,?_,?_⟩
  · intro Q hQ
    have zero : F Q=0 := hQ
    constructor
    · change demand (R (F Q))=0
      rw [zero,map_zero,map_zero]
    · change demand (metricKernelProjection metric F Q)=demand Q
      rw [metricKernelProjection_of_mem metric F Q hQ]
  · ext w
    change demand (R (F (R w)))=demand (R w)
    rw [right w]
  · ext w
    change demand (R w-R (F (R w)))=0
    rw [right w,sub_self,map_zero]

/-- The same scalar weight is applied to both full demands. Only the
row part contributes to the true normal coefficient. -/
theorem fullDemandParts_weighted (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (F : S₁→L[ℝ] N₁)
    (onto : Surjective F) (demand : StrongDual ℝ S₁) (weight : ℝ) :
    let a := weight • fullRowDemand metric F demand
    let b := weight • fullKernelDemand metric F demand
    a+b=weight • demand ∧ (∀ Q∈F.ker,a Q=0 ∧ b Q=weight*demand Q) ∧
      metricRowCoefficient metric F a=weight • metricRowCoefficient metric F demand ∧
      metricRowCoefficient metric F b=0 := by
  intro a b
  obtain ⟨sum,split,same,zero⟩ := fullDemandParts_exact metric positive F onto demand
  have scale (T : StrongDual ℝ S₁) :
      metricRowCoefficient metric F (weight • T)=weight • metricRowCoefficient metric F T := by
    ext w
    rfl
  constructor
  · exact (smul_add weight _ _).symm.trans (congrArg (fun T : StrongDual ℝ S₁ => weight • T) sum)
  refine ⟨?_,(scale _).trans (congrArg (fun T : StrongDual ℝ N₁ => weight • T) same),?_⟩
  · intro Q h
    change weight*fullRowDemand metric F demand Q=0 ∧ weight*fullKernelDemand metric F demand Q=weight*demand Q
    exact ⟨(congrArg (fun v : ℝ => weight*v) (split Q h).1).trans (mul_zero weight),
      congrArg (fun v : ℝ => weight*v) (split Q h).2⟩
  · change metricRowCoefficient metric F (weight • fullKernelDemand metric F demand)=0
    rw [scale,zero,smul_zero]

/-- Naturality of the entire weighted right inverse and kernel projection
under actual equivalences of both stress and output. The two domain
metrics are related by their full bilinear identity. -/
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

/-- An invertible change of output alone leaves the kernel projection
unchanged and composes out of the right inverse. -/
theorem fullMetricRow_output_change {N₂ : Type*} [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂]
    [FiniteDimensional ℝ N₂] (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (F : S₁→L[ℝ] N₁) (onto : Surjective F)
    (output : N₁≃L[ℝ] N₂) :
    let G := output.toContinuousLinearMap.comp F
    (metricRowRightInverse metric G).comp output.toContinuousLinearMap=metricRowRightInverse metric F ∧
      metricKernelProjection metric G=metricKernelProjection metric F := by
  intro G
  obtain ⟨inv,proj⟩ := fullMetricRow_transport metric metric positive positive F G onto
    (ContinuousLinearEquiv.refl ℝ S₁) output (fun _ _ => rfl) (fun _ => rfl)
  exact ⟨ContinuousLinearMap.ext (fun w => DFunLike.congr_fun inv w),
    ContinuousLinearMap.ext (fun Q => DFunLike.congr_fun proj Q)⟩

/-- The full differential keeps the derivative of a moving output basis.
On a kernel vector its contribution to the differentiated row vanishes.
All derivatives of the transported inverse and of the kernel projector
agree as whole operators in the same stress coordinates. -/
theorem fullMetricRow_output_change_derivative {X N₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂]
    [FiniteDimensional ℝ N₂] (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (F : X→S₁→L[ℝ] N₁) (G : X→S₁→L[ℝ] N₂) (output : X→N₁≃L[ℝ] N₂)
    (x : X) (hf : DifferentiableAt ℝ F x)
    (ho : DifferentiableAt ℝ (fun z => (output z).toContinuousLinearMap) x)
    (onto : Surjective (F x))
    (align : G=ᶠ[𝓝 x] fun z => (output z).toContinuousLinearMap.comp (F z)) :
    let L := fun z => (output z).toContinuousLinearMap
    let R := fun z => metricRowRightInverse metric (F z)
    let R₂ := fun z => metricRowRightInverse metric (G z)
    (∀ ξ Q,fderiv ℝ G x ξ Q=L x (fderiv ℝ F x ξ Q)+fderiv ℝ L x ξ (F x Q)) ∧
    (∀ ξ (Q : (F x).ker),fderiv ℝ G x ξ Q=L x (fderiv ℝ F x ξ Q)) ∧
    (∀ ξ w,fderiv ℝ R x ξ w=R₂ x (fderiv ℝ L x ξ w)+fderiv ℝ R₂ x ξ (L x w)) ∧
    ∀ k : ℕ,iteratedFDeriv ℝ k (fun z => (R₂ z).comp (L z)) x=iteratedFDeriv ℝ k R x ∧
      iteratedFDeriv ℝ k (fun z => metricKernelProjection metric (G z)) x=
        iteratedFDeriv ℝ k (fun z => metricKernelProjection metric (F z)) x := by
  intro L R R₂
  have hG := (ho.hasFDerivAt.clm_comp hf.hasFDerivAt).congr_of_eventuallyEq align
  have fullG : Surjective (G x) := by
    rw [align.self_of_nhds]
    exact (output x).surjective.comp onto
  have rg : DifferentiableAt ℝ R₂ x :=
    ((metricRowRightInverse_smooth metric positive (G x) fullG).differentiableAt (by simp)).comp x
      hG.differentiableAt
  have «on» : ∀ᶠ z in 𝓝 x,Surjective (F z) :=
    hf.continuousAt.eventually (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds onto)
  have same : ∀ᶠ z in 𝓝 x,(R₂ z).comp (L z)=R z ∧
      metricKernelProjection metric (G z)=metricKernelProjection metric (F z) := by
    filter_upwards [«on»,align] with z hz eq
    change (metricRowRightInverse metric (G z)).comp (output z).toContinuousLinearMap=metricRowRightInverse metric (F z) ∧ _
    rw [eq]
    exact fullMetricRow_output_change metric positive (F z) hz (output z)
  have ri : (fun z => (R₂ z).comp (L z))=ᶠ[𝓝 x] R := same.mono (fun _ h => h.1)
  have pi₀ : (fun z => metricKernelProjection metric (G z))=ᶠ[𝓝 x]
      fun z => metricKernelProjection metric (F z) := same.mono (fun _ h => h.2)
  have deriv (ξ : X) (Q : S₁) : fderiv ℝ G x ξ Q=L x (fderiv ℝ F x ξ Q)+fderiv ℝ L x ξ (F x Q) :=
    congrArg (fun H : X→L[ℝ] S₁→L[ℝ] N₂ => H ξ Q) hG.fderiv
  refine ⟨deriv,?_,?_,?_⟩
  · intro ξ Q
    have zero : F x Q=0 := Q.property
    simpa only [zero,map_zero,add_zero] using deriv ξ Q
  · intro ξ w
    have differential := (rg.hasFDerivAt.clm_comp ho.hasFDerivAt).congr_of_eventuallyEq ri.symm
    exact congrArg (fun H : X→L[ℝ] N₁→L[ℝ] S₁ => H ξ w) differential.fderiv
  · intro k
    exact ⟨(ri.iteratedFDeriv ℝ k).eq_of_nhds,(pi₀.iteratedFDeriv ℝ k).eq_of_nhds⟩

/-- Coordinate transport of the original invariant demands in every
spatial derivative order. A varying stress identification is inside the
differentiated functions. -/
theorem fullDemandParts_transport_jets {X S₂ N₂ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂] [FiniteDimensional ℝ N₂]
    (metric : X→S₁≃L[ℝ] StrongDual ℝ S₁) (metric₂ : X→S₂≃L[ℝ] StrongDual ℝ S₂)
    (F : X→S₁→L[ℝ] N₁) (G : X→S₂→L[ℝ] N₂)
    (source : X→S₁≃L[ℝ] S₂) (output : X→N₁≃L[ℝ] N₂)
    (T : X→StrongDual ℝ S₁) (T₂ : X→StrongDual ℝ S₂) (x : X)
    (continuous : ContinuousAt F x) (onto : Surjective (F x))
    (charts : ∀ᶠ z in 𝓝 x,(∀ v:S₁,v≠0→0<metric z v v) ∧ (∀ v:S₂,v≠0→0<metric₂ z v v) ∧
      (∀ v w,metric₂ z (source z v) (source z w)=metric z v w) ∧
      (∀ v,G z (source z v)=output z (F z v)) ∧ (∀ v,T₂ z (source z v)=T z v)) :
    ∀ k : ℕ,
      iteratedFDeriv ℝ k (fun z => (metricRowCoefficient (metric₂ z) (G z) (T₂ z)).comp
        (output z).toContinuousLinearMap) x=iteratedFDeriv ℝ k (fun z => metricRowCoefficient (metric z) (F z) (T z)) x ∧
      iteratedFDeriv ℝ k (fun z => (fullRowDemand (metric₂ z) (G z) (T₂ z)).comp
        (source z).toContinuousLinearMap) x=iteratedFDeriv ℝ k (fun z => fullRowDemand (metric z) (F z) (T z)) x ∧
      iteratedFDeriv ℝ k (fun z => (fullKernelDemand (metric₂ z) (G z) (T₂ z)).comp
        (source z).toContinuousLinearMap) x=iteratedFDeriv ℝ k (fun z => fullKernelDemand (metric z) (F z) (T z)) x := by
  have epi : ∀ᶠ z in 𝓝 x,Surjective (F z) :=
    continuous.eventually (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds onto)
  have all := (charts.and epi).mono (fun z h => fullDemandParts_transport (metric z) (metric₂ z)
    h.1.1 h.1.2.1 (F z) (G z) h.2 (source z) (output z) h.1.2.2.1 h.1.2.2.2.1
    (T z) (T₂ z) h.1.2.2.2.2)
  intro k
  constructor
  · apply Filter.EventuallyEq.eq_of_nhds
    apply Filter.EventuallyEq.iteratedFDeriv
    exact all.mono (fun _ h => h.1)
  constructor
  · apply Filter.EventuallyEq.eq_of_nhds
    apply Filter.EventuallyEq.iteratedFDeriv
    exact all.mono (fun _ h => h.2.1)
  · apply Filter.EventuallyEq.eq_of_nhds
    apply Filter.EventuallyEq.iteratedFDeriv
    exact all.mono (fun _ h => h.2.2)


/-- An original demand which vanishes on the full kernel has an exact,
unique transpose on the row space. This statement uses no comparison to
any other coordinate metric. -/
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

/-- On one true material normal fiber both the entire packet row and its
frozen-angle jet change by the single isometry coming from the actual
normal bases and paid row order. The inverse and the two pieces of the
forcing therefore read the same original stress. -/
theorem completeObservation_demand_transport {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {m r h a : ℕ} (oldNames newNames : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E a)) (oldBasis newBasis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (shape : S₁→L[ℝ] (CriticalEmbedding.E (m+1)×CriticalEmbedding.E a))
    (angular : B→L[ℝ] S₁→L[ℝ] (CriticalEmbedding.E (m+1)×CriticalEmbedding.E a))
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (onto : Surjective ((completeObservationMap oldNames W oldBasis).comp shape))
    (demand : StrongDual ℝ S₁) :
    let old := completeObservationMap oldNames W oldBasis
    let current := completeObservationMap newNames W newBasis
    let F := old.comp shape
    let G := current.comp shape
    let Dprev := ((ContinuousLinearMap.compL ℝ S₁ _ _) old).comp angular
    let D₁ := ((ContinuousLinearMap.compL ℝ S₁ _ _) current).comp angular
    let L := (completeObservationOutputEquiv oldNames newNames W oldBasis newBasis).toContinuousLinearEquiv
    Surjective G ∧ (metricRowRightInverse metric G).comp L.toContinuousLinearMap=metricRowRightInverse metric F ∧
    metricKernelProjection metric G=metricKernelProjection metric F ∧
    fullRowDemand metric G demand=fullRowDemand metric F demand ∧
    fullKernelDemand metric G demand=fullKernelDemand metric F demand ∧
    ∀ v Q,metricRowCoefficient metric G demand (D₁ v Q)=metricRowCoefficient metric F demand (Dprev v Q) := by
  intro old current F G Dprev D₁ L
  obtain ⟨alignment,derivative⟩ := completeObservation_output_pair oldNames newNames W oldBasis newBasis shape angular
  have rowEq : G=L.toContinuousLinearMap.comp F := alignment.symm
  have sur : Surjective G := by
    rw [rowEq]
    exact L.surjective.comp onto
  have rows (Q : S₁) : G Q=L (F Q) := DFunLike.congr_fun rowEq Q
  obtain ⟨inverse,project⟩ := fullMetricRow_output_change metric positive F onto L
  rw [←rowEq] at inverse project
  obtain ⟨coef,mean,ker⟩ := fullDemandParts_transport metric metric positive positive F G onto
    (ContinuousLinearEquiv.refl ℝ S₁) L (fun _ _ => rfl) rows demand demand (fun _ => rfl)
  refine ⟨sur,inverse,project,ContinuousLinearMap.ext (fun Q => DFunLike.congr_fun mean Q),
    ContinuousLinearMap.ext (fun Q => DFunLike.congr_fun ker Q),?_⟩
  intro v Q
  have jet : L (Dprev v Q)=D₁ v Q := DFunLike.congr_fun (DFunLike.congr_fun derivative v) Q
  rw [←jet]
  exact DFunLike.congr_fun coef (Dprev v Q)

/-- The genuine split of any smooth varying demand remains smooth on the
surjective locus of its own row. -/
theorem fullDemandParts_smoothOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X}
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (onto : ∀ x∈Ω,Surjective (row x)) :
    ContDiffOn ℝ ∞ (fun x => fullRowDemand metric (row x) (demand x)) Ω ∧
      ContDiffOn ℝ ∞ (fun x => fullKernelDemand metric (row x) (demand x)) Ω := by
  have inv : ContDiffOn ℝ ∞ (fun x => metricRowRightInverse metric (row x)) Ω := by
    intro x hx
    exact (metricRowRightInverse_smooth metric positive (row x) (onto x hx)).comp_contDiffWithinAt x (sr x hx)
  have proj : ContDiffOn ℝ ∞ (fun x => metricKernelProjection metric (row x)) Ω :=
    contDiffOn_metricKernelProjection (fun _ : X => metric) row contDiffOn_const sr (fun _ _ => positive) onto
  exact ⟨(sd.clm_comp inv).clm_comp sr,sd.clm_comp proj⟩

private theorem completeMeanReaders_smooth (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) :
    ContDiffOn ℝ ∞ (completeMeanReaders metric) {F : S₁→L[ℝ] N₁ | Surjective F} := by
  let U : Set (S₁→L[ℝ] N₁) := {F | Surjective F}
  have first : ContDiffOn ℝ ∞ (metricRowRightInverse metric : (S₁→L[ℝ] N₁)→N₁→L[ℝ] S₁) U :=
    fun F h => (metricRowRightInverse_smooth metric positive F h).contDiffWithinAt
  have second : ContDiffOn ℝ ∞ (metricKernelProjection metric : (S₁→L[ℝ] N₁)→S₁→L[ℝ] S₁) U :=
    contDiffOn_metricKernelProjection (fun _ : S₁→L[ℝ] N₁ => metric) id
      contDiffOn_const contDiff_id.contDiffOn (fun _ _ => positive) (fun _ h => h)
  exact (spectralPostSmooth (G:=StrongDual ℝ S₁ →L[ℝ] StrongDual ℝ N₁)
    (ContinuousLinearMap.compL ℝ N₁ S₁ ℝ).flip first).prodMk
    (spectralPostSmooth (G:=StrongDual ℝ S₁ →L[ℝ] StrongDual ℝ S₁)
      (ContinuousLinearMap.compL ℝ S₁ S₁ ℝ).flip second)

/-- A uniform operator price for the two readers automatically applies to
every later demand by multiplication by its norm. -/
def FullMeanReaderJetPrice (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (order : ℕ) (price : ℝ)
    (F : S₁→L[ℝ] N₁) : Prop :=
  ‖metricKernelProjection metric F‖≤price ∧
  (∀ k≤order,‖iteratedFDeriv ℝ k (metricKernelProjection metric : (S₁→L[ℝ] N₁)→S₁→L[ℝ] S₁) F‖≤price) ∧
  (∀ demand : StrongDual ℝ S₁,‖metricRowCoefficient metric F demand‖≤price*‖demand‖ ∧
    ‖demand.comp (metricKernelProjection metric F)‖≤price*‖demand‖) ∧
  ∀ k≤order,‖iteratedFDeriv ℝ k (completeMeanReaders metric : (S₁→L[ℝ] N₁)→_) F‖≤price

/-- The actual weighted right inverse and all its derivatives with respect
to the entire shape operator at this point. -/
def FullMetricRowJetPrice (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (order : ℕ) (price : ℝ)
    (F : S₁→L[ℝ] N₁) : Prop :=
  Surjective F ∧ Function.RightInverse (metricRowRightInverse metric F) F ∧
  ‖metricRowRightInverse metric F‖≤price ∧
  ∀ k≤order,‖iteratedFDeriv ℝ k (metricRowRightInverse metric : (S₁→L[ℝ] N₁)→N₁→L[ℝ] S₁) F‖≤price

/-- A closed tube about a compact family of full rows lies entirely in the
surjective locus. On the entire tube the weighted right inverse has one price
through any fixed order, including in directions transverse to the family. -/
theorem compact_full_metric_and_mean_jets (K : Set (S₁→L[ℝ] N₁)) (compact : IsCompact K)
    (onto : ∀ C∈K,Surjective C) (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (order : ℕ) (early : ℝ) (hearly : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∃ price>0,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ →
      FullMetricRowJetPrice metric order price F ∧ FullMeanReaderJetPrice metric order price F := by
  classical
  let A := S₁→L[ℝ] N₁
  let U : Set A := {F | Surjective F}
  have opened : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  obtain ⟨d,hd,«near»⟩ := compact_full_row_rank_radius K compact onto
  let δ₁ := min d early
  have hδ : 0<δ₁ := lt_min hd hearly
  let tube : Set A := (fun z : A×A => z.1+z.2) '' (K ×ˢ Metric.closedBall (0:A) δ₁)
  have kt : IsCompact tube :=
    (compact.prod (isCompact_closedBall (0:A) δ₁)).image (continuous_fst.add continuous_snd)
  have sub : tube⊆U := by
    rintro F ⟨⟨C,P⟩,⟨hC,hP⟩,rfl⟩
    apply «near» C hC (C+P)
    rw [show C+P-C=P by abel]
    exact (show ‖P‖≤δ₁ by simpa only [Metric.mem_closedBall,dist_zero_right] using hP).trans (min_le_left _ _)
  let R : A→N₁→L[ℝ] S₁ := metricRowRightInverse metric
  have smooth : ContDiffOn ℝ ∞ R U := fun F hF =>
    (metricRowRightInverse_smooth metric positive F hF).contDiffWithinAt
  obtain ⟨price,hprice,bnd⟩ := compactChartFiniteOrders order (fun _ : Unit => R)
    (fun _ => tube) (fun _ => U) (fun _ => kt) (fun _ => opened) (fun _ => sub)
    (fun _ => smooth.of_le (by simp))
  obtain ⟨mean,hmean,mb⟩ := compactChartFiniteOrders order (fun _ : Unit => completeMeanReaders (N₁:=N₁) metric) (fun _ => tube) (fun _ => U) (fun _ => kt) (fun _ => opened) (fun _ => sub)
    (fun _ => (completeMeanReaders_smooth (N₁:=N₁) metric positive).of_le (by simp))
  let proj : A→S₁→L[ℝ] S₁ := metricKernelProjection metric
  have sp : ContDiffOn ℝ ∞ proj U :=
    contDiffOn_metricKernelProjection (fun _ : A => metric) id contDiffOn_const contDiff_id.contDiffOn
      (fun _ _ => positive) (fun _ h => h)
  obtain ⟨p,hp,pb⟩ := compactChartFiniteOrders order (fun _ : Unit => proj)
    (fun _ => tube) (fun _ => U) (fun _ => kt) (fun _ => opened) (fun _ => sub)
    (fun _ => sp.of_le (by simp))
  let total := max price (max mean p)
  have br : price≤total := le_max_left _ _
  have bm : mean≤total := (le_max_left _ _).trans (le_max_right _ _)
  have bp : p≤total := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨δ₁,hδ,min_le_right _ _,total,hprice.trans_le br,?_⟩
  intro C hC F close
  have member : F∈tube := by
    refine ⟨(C,F-C),⟨hC,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right] using close
    · change C+(F-C)=F
      abel
  have surj : Surjective F := sub member
  constructor
  · refine ⟨surj,metricRowRightInverse_rightInverse metric positive F surj,?_,?_⟩
    · have b₀ : ‖R F‖≤price := by
        simpa only [norm_iteratedFDeriv_zero] using bnd () 0 (Nat.zero_le _) F member
      exact b₀.trans br
    · intro k hk
      exact (bnd () k hk F member).trans br
  · have pn : ‖proj F‖≤p := by
      simpa only [norm_iteratedFDeriv_zero] using pb () 0 (Nat.zero_le _) F member
    refine ⟨pn.trans bp,fun k hk => (pb () k hk F member).trans bp,?_,?_⟩
    · have b₀ : ‖completeMeanReaders metric F‖≤mean := by
        simpa only [norm_iteratedFDeriv_zero] using mb () 0 (Nat.zero_le _) F member
      intro demand
      obtain ⟨coef,res⟩ := completeMeanReaders_apply metric F demand
      rw [←coef,←res]
      change max ‖(completeMeanReaders metric F).1‖ ‖(completeMeanReaders metric F).2‖≤mean at b₀
      have first : ‖(completeMeanReaders metric F).1‖≤total :=
        (le_max_left _ _).trans (b₀.trans bm)
      have second : ‖(completeMeanReaders metric F).2‖≤total :=
        (le_max_right _ _).trans (b₀.trans bm)
      exact ⟨((completeMeanReaders metric F).1.le_opNorm demand).trans
        (mul_le_mul_of_nonneg_right first (norm_nonneg _)),
        ((completeMeanReaders metric F).2.le_opNorm demand).trans
        (mul_le_mul_of_nonneg_right second (norm_nonneg _))⟩
    · intro k hk
      exact (mb () k hk F member).trans bm

/-- The entire previously purchased closed row tube keeps all subsequent finite-order prices. -/
theorem compact_full_metric_and_mean_jets_on_paid_tube
    (K : Set (S₁ →L[ℝ] N₁)) (compact : IsCompact K) (δ : ℝ) (_hδ : 0 < δ)
    (fullNear : ∀ C ∈ K, ∀ F : S₁ →L[ℝ] N₁, ‖F-C‖ ≤ δ → Surjective F)
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q : S₁, Q ≠ 0 → 0 < metric Q Q) :
    ∀ m : ℕ, ∃ price > (0 : ℝ), ∀ C ∈ K, ∀ F : S₁ →L[ℝ] N₁, ‖F-C‖ ≤ δ →
      FullMetricRowJetPrice metric m price F ∧ FullMeanReaderJetPrice metric m price F := by
  let A := S₁ →L[ℝ] N₁
  let tube : Set A := (fun z : A × A => z.1 + z.2) '' (K ×ˢ Metric.closedBall (0:A) δ)
  have kt : IsCompact tube :=
    (compact.prod (isCompact_closedBall (0:A) δ)).image (continuous_fst.add continuous_snd)
  have ontoTube : ∀ F ∈ tube, Surjective F := by
    rintro F ⟨⟨C,P⟩,⟨hC,hP⟩,rfl⟩
    apply fullNear C hC (C+P)
    rw [show C+P-C=P by abel]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hP
  intro m
  obtain ⟨η,hη,_,price,hprice,pays⟩ :=
    compact_full_metric_and_mean_jets tube kt ontoTube metric positive m 1 zero_lt_one
  refine ⟨price,hprice,?_⟩
  intro C hC F close
  have member : F ∈ tube := by
    refine ⟨(C,F-C),⟨hC,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right] using close
    · change C+(F-C)=F
      abel
  exact pays F member F (by simpa only [sub_self,norm_zero] using hη.le)

theorem compact_full_metric_row_jets (K : Set (S₁→L[ℝ] N₁)) (compact : IsCompact K)
    (onto : ∀ C∈K,Surjective C) (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (order : ℕ) (early : ℝ) (hearly : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∃ price>0,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ →
      FullMetricRowJetPrice metric order price F := by
  obtain ⟨δ₁,hδ,cap,price,hprice,pays⟩ :=
    compact_full_metric_and_mean_jets K compact onto metric positive order early hearly
  exact ⟨δ₁,hδ,cap,price,hprice,fun C hC F hF => (pays C hC F hF).1⟩

/-- Postcomposing a smooth family of complete operators with a fixed
covector costs at most its norm in every derivative order. -/
private theorem fixedDemand_jet_le
    {A B X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (demand : StrongDual ℝ B) (family : X→A→L[ℝ] B) (x : X)
    (smooth : ContDiffAt ℝ ∞ family x) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z => demand.comp (family z)) x‖ ≤
      ‖demand‖*‖iteratedFDeriv ℝ k family x‖ := by
  let post := (ContinuousLinearMap.compL ℝ A B ℝ) demand
  have normPost : ‖post‖≤‖demand‖ :=
    post.opNorm_le_bound (norm_nonneg _) (fun L => demand.opNorm_comp_le L)
  change ‖iteratedFDeriv ℝ k (post ∘ family) x‖≤_
  rw [post.iteratedFDeriv_comp_left smooth (by simp : (k:ℕ∞ω)≤∞)]
  exact (post.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_right normPost (norm_nonneg _))

/-- The price also bounds the actual two fixed-demand functions at every
order, including nonzero orders. The demand may be supplied after the
price and can have arbitrary norm. -/
theorem FullMeanReaderJetPrice.fixed_demand (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (order : ℕ) (price : ℝ)
    (F : S₁→L[ℝ] N₁) (inversePrice : FullMetricRowJetPrice metric order price F)
    (readerPrice : FullMeanReaderJetPrice metric order price F) (demand : StrongDual ℝ S₁)
    (k : ℕ) (hk : k≤order) :
    ‖iteratedFDeriv ℝ k (fun C : S₁→L[ℝ] N₁ => metricRowCoefficient metric C demand) F‖≤
        price*‖demand‖ ∧
    ‖iteratedFDeriv ℝ k (fun C : S₁→L[ℝ] N₁ => demand.comp (metricKernelProjection metric C)) F‖≤
        price*‖demand‖ := by
  let U := {C : S₁→L[ℝ] N₁ | Surjective C}
  have opened : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have proj : ContDiffOn ℝ ∞ (metricKernelProjection metric : (S₁→L[ℝ] N₁)→S₁→L[ℝ] S₁) U :=
    contDiffOn_metricKernelProjection (fun _ : S₁→L[ℝ] N₁ => metric) id
      contDiffOn_const contDiff_id.contDiffOn (fun _ _ => positive) (fun _ h => h)
  have regular := (proj F inversePrice.1).contDiffAt (opened.mem_nhds inversePrice.1)
  rw [mul_comm price]
  exact ⟨(fixedDemand_jet_le demand (metricRowRightInverse metric) F
      (metricRowRightInverse_smooth metric positive F inversePrice.1) k).trans
      (mul_le_mul_of_nonneg_left (inversePrice.2.2.2 k hk) (norm_nonneg _)),
    (fixedDemand_jet_le demand (metricKernelProjection metric) F regular k).trans
      (mul_le_mul_of_nonneg_left (readerPrice.2.1 k hk) (norm_nonneg _))⟩

/-- A scale computed from the actual spatial derivatives of a row at the
point. Its powers dominate every positive order through the chosen order. -/
def spatialRowJetScale {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] (row : X→A) (x : X) (order : ℕ) : ℝ :=
  max 1 (∑ i∈Finset.range (order+1),‖iteratedFDeriv ℝ i row x‖)

private theorem spatialRowJetScale_power {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] (row : X→A) (x : X) (order i : ℕ)
    (pos : 1 ≤ i) (hi : i≤order) :
    ‖iteratedFDeriv ℝ i row x‖≤(spatialRowJetScale row x order)^i := by
  let d := spatialRowJetScale row x order
  have one : 1≤d := le_max_left _ _
  have term : ‖iteratedFDeriv ℝ i row x‖≤d :=
    (Finset.single_le_sum (f:=fun l => ‖iteratedFDeriv ℝ l row x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_max_right _ _)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  apply term.trans
  rw [pow_succ]
  have step : (1:ℝ)≤d^a := one_le_pow₀ one
  simpa only [one_mul] using mul_le_mul_of_nonneg_right step (zero_le_one.trans one)

private theorem isOpen_spatial_operator_domain {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    (row : X→A) {Ω : Set X} {U : Set A} (oΩ : IsOpen Ω) (oU : IsOpen U)
    (rowContinuous : ContinuousOn row Ω) : IsOpen (Ω∩row ⁻¹' U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  exact Filter.inter_mem (oΩ.mem_nhds hy.1)
    (((rowContinuous y hy.1).continuousAt (oΩ.mem_nhds hy.1)).eventually (oU.mem_nhds hy.2))

/-- Localize composition to the open smooth locus of the outer function.
Only the value of the row at the center has to belong to that locus. -/
theorem spatial_operator_comp_price {X A B : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (row : X→A) (op : A→B)
    {Ω : Set X} {U : Set A} (openΩ : IsOpen Ω) (openU : IsOpen U)
    (sr : ContDiffOn ℝ ∞ row Ω) (so : ContDiffOn ℝ ∞ op U)
    (x : X) (hx : x∈Ω) (hr : row x∈U) (order k : ℕ) (hk : k≤order)
    (price : ℝ) (fees : ∀ i≤k,‖iteratedFDeriv ℝ i op (row x)‖≤price) :
    ‖iteratedFDeriv ℝ k (op ∘ row) x‖≤(k.factorial:ℝ)*price*(spatialRowJetScale row x order)^k := by
  let V := Ω∩row ⁻¹' U
  have ov : IsOpen V := isOpen_spatial_operator_domain row openΩ openU sr.continuousOn
  have hv : x∈V := ⟨hx,hr⟩
  have outer (i : ℕ) (hi : i≤k) : ‖iteratedFDerivWithin ℝ i op U (row x)‖≤price := by
    rw [iteratedFDerivWithin_of_isOpen i openU hr]
    exact fees i hi
  have inner (i : ℕ) (pos : 1 ≤ i) (hi : i≤k) :
      ‖iteratedFDerivWithin ℝ i row V x‖≤(spatialRowJetScale row x order)^i := by
    rw [iteratedFDerivWithin_of_isOpen i ov hv]
    exact spatialRowJetScale_power row x order i pos (hi.trans hk)
  have bound := norm_iteratedFDerivWithin_comp_le so (sr.mono (show V⊆Ω from fun _ h => h.1))
    (by simp : (k:ℕ∞ω)≤∞) openU.uniqueDiffOn ov.uniqueDiffOn (show MapsTo row V U from fun _ h => h.2)
    hv outer inner
  rwa [iteratedFDerivWithin_of_isOpen k ov hv] at bound

/-- The explicit spatial Leibniz sum for a later varying demand. The scale
comes from the complete row; no derivative of the demand is hidden in
the earlier constant. -/
def spatialMeanReaderFee {X A S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup S] [NormedSpace ℝ S]
    (row : X→A) (demand : X→StrongDual ℝ S) (x : X) (order k : ℕ) (price : ℝ) : ℝ :=
  ∑ i∈Finset.range (k+1),(k.choose i:ℝ)*
    ((i.factorial:ℝ)*price*(spatialRowJetScale row x order)^i)*‖iteratedFDeriv ℝ (k-i) demand x‖

private theorem spatial_reader_apply_price {X A S B : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (row : X→A) (reader : A→StrongDual ℝ S→L[ℝ] B) (demand : X→StrongDual ℝ S)
    {Ω : Set X} {U : Set A} (oΩ : IsOpen Ω) (oU : IsOpen U)
    (sr : ContDiffOn ℝ ∞ row Ω) (so : ContDiffOn ℝ ∞ reader U) (sd : ContDiffOn ℝ ∞ demand Ω)
    (x : X) (hx : x∈Ω) (hr : row x∈U) (order k : ℕ) (hk : k≤order)
    (price : ℝ) (fees : ∀ i≤k,‖iteratedFDeriv ℝ i reader (row x)‖≤price) :
    ‖iteratedFDeriv ℝ k (fun z => reader (row z) (demand z)) x‖≤
      spatialMeanReaderFee row demand x order k price := by
  let V := Ω∩row ⁻¹' U
  have ov : IsOpen V := isOpen_spatial_operator_domain row oΩ oU sr.continuousOn
  have hv : x∈V := ⟨hx,hr⟩
  have sub : V⊆Ω := fun _ h => h.1
  have map : MapsTo row V U := fun _ h => h.2
  have comp := so.comp (sr.mono sub) map
  have product := norm_iteratedFDerivWithin_clm_apply comp (sd.mono sub) ov.uniqueDiffOn hv
    (by simp : (k:ℕ∞ω)≤∞)
  rw [iteratedFDerivWithin_of_isOpen k ov hv] at product
  apply product.trans
  apply Finset.sum_le_sum
  intro i hi
  have ik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [iteratedFDerivWithin_of_isOpen i ov hv,iteratedFDerivWithin_of_isOpen (k-i) ov hv]
  have bound := spatial_operator_comp_price row reader oΩ oU sr so x hx hr order i (ik.trans hk)
    price (fun t ht => fees t (ht.trans ik))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by positivity)) (norm_nonneg _)

private theorem spectralFlipJet {A V W Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : V →L[ℝ] W →L[ℝ] Y) (hL : ‖L‖ ≤ 1)
    {op : A → W} {x : A} (h : ContDiffAt ℝ ∞ op x)
    (i : ℕ) {p : ℝ} (fee : ‖iteratedFDeriv ℝ i op x‖ ≤ p) :
    ‖iteratedFDeriv ℝ i (L.flip ∘ op) x‖ ≤ p := by
  have bound : ‖L.flip‖ ≤ 1 := (ContinuousLinearMap.opNorm_flip L).le.trans hL
  exact (L.flip.norm_iteratedFDeriv_comp_left h (by simp : (i:ℕ∞ω)≤∞)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) bound).trans fee)

/-- An operator and its full stress covector can both move with the spatial
coordinate. The operator-lifting map has norm at most one. -/
private theorem spatial_variable_demand_price {X A S B : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (row : X→A) (op : A→B→L[ℝ] S) (demand : X→StrongDual ℝ S)
    {Ω : Set X} {U : Set A} (oΩ : IsOpen Ω) (oU : IsOpen U)
    (sr : ContDiffOn ℝ ∞ row Ω) (so : ContDiffOn ℝ ∞ op U) (sd : ContDiffOn ℝ ∞ demand Ω)
    (x : X) (hx : x∈Ω) (hr : row x∈U) (order k : ℕ) (hk : k≤order)
    (price : ℝ) (fees : ∀ i≤k,‖iteratedFDeriv ℝ i op (row x)‖≤price) :
    ‖iteratedFDeriv ℝ k (fun z => (demand z).comp (op (row z))) x‖≤
      spatialMeanReaderFee row demand x order k price := by
  let lift : (B →L[ℝ] S) →L[ℝ] StrongDual ℝ S →L[ℝ] StrongDual ℝ B :=
    (ContinuousLinearMap.compL ℝ B S ℝ).flip
  have lifted : ContDiffOn ℝ ∞ (lift ∘ op) U :=
    spectralPostSmooth (F:=B →L[ℝ] S) (G:=StrongDual ℝ S →L[ℝ] StrongDual ℝ B) lift so
  have sc := so.contDiffAt (oU.mem_nhds hr)
  apply spatial_reader_apply_price row (lift ∘ op) demand oΩ oU sr lifted sd x hx hr order k hk price
  intro i hi
  exact spectralFlipJet (V:=StrongDual ℝ S) (W:=B →L[ℝ] S) (Y:=StrongDual ℝ B)
    (ContinuousLinearMap.compL ℝ B S ℝ) (ContinuousLinearMap.norm_compL_le ℝ B S ℝ) sc i (fees i hi)

/-- After a spatial chart and its forcing have been chosen, the earlier
operator price gives all spatial derivatives. The row needs to be onto
at the center alone. Its jets and those of the actual forcing enter the
displayed factorial and Leibniz costs. -/
theorem FullMeanReaderJetPrice.spatial {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X}
    (opened : IsOpen Ω) (smoothRow : ContDiffOn ℝ ∞ row Ω) (smoothDemand : ContDiffOn ℝ ∞ demand Ω)
    (x : X) (hx : x∈Ω) (order : ℕ) (price : ℝ)
    (inversePrice : FullMetricRowJetPrice metric order price (row x))
    (readerPrice : FullMeanReaderJetPrice metric order price (row x)) (k : ℕ) (hk : k≤order) :
    let scale := spatialRowJetScale row x order
    let fee := spatialMeanReaderFee row demand x order k price
    ‖iteratedFDeriv ℝ k (fun z => metricRowRightInverse metric (row z)) x‖≤
        (k.factorial:ℝ)*price*scale^k ∧
    ‖iteratedFDeriv ℝ k (fun z => metricKernelProjection metric (row z)) x‖≤
        (k.factorial:ℝ)*price*scale^k ∧
    ‖iteratedFDeriv ℝ k (fun z => metricRowCoefficient metric (row z) (demand z)) x‖≤fee ∧
    ‖iteratedFDeriv ℝ k (fun z => (demand z).comp (metricKernelProjection metric (row z))) x‖≤fee := by
  intro scale fee
  let A := S₁→L[ℝ] N₁
  let U := {F : A | Surjective F}
  have oU : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have hr : row x∈U := inversePrice.1
  let R : A→N₁→L[ℝ] S₁ := metricRowRightInverse metric
  let P : A→S₁→L[ℝ] S₁ := metricKernelProjection metric
  have rs : ContDiffOn ℝ ∞ R U := fun F hF =>
    (metricRowRightInverse_smooth metric positive F hF).contDiffWithinAt
  have ps : ContDiffOn ℝ ∞ P U :=
    contDiffOn_metricKernelProjection (fun _ : A => metric) id contDiffOn_const contDiff_id.contDiffOn
      (fun _ _ => positive) (fun _ h => h)
  have rb (i : ℕ) (hi : i≤k) := inversePrice.2.2.2 i (hi.trans hk)
  have pb (i : ℕ) (hi : i≤k) := readerPrice.2.1 i (hi.trans hk)
  exact ⟨spatial_operator_comp_price row R opened oU smoothRow rs x hx hr order k hk price rb,
    spatial_operator_comp_price row P opened oU smoothRow ps x hx hr order k hk price pb,
    spatial_variable_demand_price row R demand opened oU smoothRow rs smoothDemand x hx hr order k hk price rb,
    spatial_variable_demand_price row P demand opened oU smoothRow ps smoothDemand x hx hr order k hk price pb⟩

/-- The actual normal mean coefficient carries the factor `-1/2`. -/
theorem FullMeanReaderJetPrice.spatial_normal_mean {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X} (opened : IsOpen Ω)
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (x : X) (hx : x∈Ω)
    (J : ℕ) (K : ℝ) (hR : FullMetricRowJetPrice metric J K (row x))
    (hP : FullMeanReaderJetPrice metric J K (row x)) (k : ℕ) (hk : k≤J) :
    ‖iteratedFDeriv ℝ k (fun z => (-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)) x‖≤
      (1/2:ℝ)*spatialMeanReaderFee row demand x J k K := by
  let coef := fun z => metricRowCoefficient metric (row z) (demand z)
  have bound := (FullMeanReaderJetPrice.spatial metric positive row demand opened sr sd x hx J K hR hP k hk).2.2.1
  have rs := (metricRowRightInverse_smooth metric positive (row x) hR.1).comp x
    (sr.contDiffAt (opened.mem_nhds hx))
  have sc : ContDiffAt ℝ ∞ coef x := (sd.contDiffAt (opened.mem_nhds hx)).clm_comp rs
  have d : ContDiffAt ℝ k coef x := sc.of_le (by simp)
  change ‖iteratedFDeriv ℝ k (fun z => (-1/2:ℝ) • coef z) x‖≤_
  rw [iteratedFDeriv_const_smul_apply' (a:=(-1/2:ℝ)) d,norm_smul]
  have half : ‖(-1/2:ℝ)‖=1/2 := by norm_num
  rw [half]
  exact mul_le_mul_of_nonneg_left bound (by norm_num)

/-- The complete position price includes all derivatives of the normal
frame and all derivatives of the true coefficient. Riesz conversion is
an isometry and adds no factor. -/
def spatialNormalPositionFee {X A S N Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (row : X→A) (demand : X→StrongDual ℝ S) (frame : X→N→L[ℝ] Y)
    (x : X) (order k : ℕ) (price : ℝ) : ℝ :=
  ∑ i∈Finset.range (k+1),(k.choose i:ℝ)*‖iteratedFDeriv ℝ i frame x‖*
    ((1/2:ℝ)*spatialMeanReaderFee row demand x order (k-i) price)

/-- The normal position built with the earlier inverse price and the
original moving frame and forcing. Each derivative splits over these same
quantities at the same material point. -/
theorem FullMeanReaderJetPrice.spatial_normal_position {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) (frame : X→N₁→L[ℝ] Y)
    {Ω : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω)
    (sf : ContDiffOn ℝ ∞ frame Ω) (x : X) (hx : x∈Ω) (J : ℕ) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (k : ℕ) (hk : k≤J) :
    let pos := fun z => frame z ((InnerProductSpace.toDual ℝ N₁).symm
      ((-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)))
    ‖iteratedFDeriv ℝ k pos x‖≤spatialNormalPositionFee row demand frame x J k K := by
  intro pos
  let sharp : StrongDual ℝ N₁ ≃ₗᵢ[ℝ] N₁ := (InnerProductSpace.toDual ℝ N₁).symm
  let coef := fun z => (-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)
  let U := {F : S₁→L[ℝ] N₁ | Surjective F}
  let V := Ω∩row ⁻¹' U
  have oU : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have ov : IsOpen V := isOpen_spatial_operator_domain row opened oU sr.continuousOn
  have hv : x∈V := ⟨hx,hR.1⟩
  have sub : V⊆Ω := fun _ h => h.1
  have inverseSmooth : ContDiffOn ℝ ∞
      (metricRowRightInverse metric : (S₁→L[ℝ] N₁)→N₁→L[ℝ] S₁) U :=
    fun F hF => (metricRowRightInverse_smooth metric positive F hF).contDiffWithinAt
  have rs : ContDiffOn ℝ ∞ (fun z => metricRowRightInverse metric (row z)) V :=
    inverseSmooth.comp (sr.mono sub) (fun _ h => h.2)
  have cs : ContDiffOn ℝ ∞ coef V := ((sd.mono sub).clm_comp rs).const_smul _
  have vs : ContDiffOn ℝ ∞ (sharp ∘ coef) V :=
    sharp.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn cs
  have applied := norm_iteratedFDerivWithin_clm_apply (sf.mono sub) vs ov.uniqueDiffOn hv
    (by simp : (k:ℕ∞ω)≤∞)
  rw [iteratedFDerivWithin_of_isOpen k ov hv] at applied
  apply applied.trans
  apply Finset.sum_le_sum
  intro i hi
  rw [iteratedFDerivWithin_of_isOpen i ov hv,iteratedFDerivWithin_of_isOpen (k-i) ov hv,
    sharp.norm_iteratedFDeriv_comp_left coef x (k-i)]
  have paid := FullMeanReaderJetPrice.spatial_normal_mean metric positive row demand opened sr sd
    x hx J K hR hP (k-i) ((Nat.sub_le _ _).trans hk)
  exact mul_le_mul_of_nonneg_left paid (mul_nonneg (by positivity) (norm_nonneg _))

/-- The weighted derivative sampled in a normal mean chart uses one
additional ordinary derivative of exactly that position. -/
theorem FullMeanReaderJetPrice.weighted_normal_position {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) (frame : X→N₁→L[ℝ] Y)
    {Ω : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω)
    (sf : ContDiffOn ℝ ∞ frame Ω) (x : X) (hx : x∈Ω) (J : ℕ) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (width : ℝ) (nonneg : 0≤width) (k : ℕ) (hk : k+1≤J) :
    let pos := fun z => frame z ((InnerProductSpace.toDual ℝ N₁).symm
      ((-1/2:ℝ) • metricRowCoefficient metric (row z) (demand z)))
    width^k*‖iteratedFDeriv ℝ k (fderiv ℝ pos) x‖≤
      width^k*spatialNormalPositionFee row demand frame x J (k+1) K := by
  intro pos
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (FullMeanReaderJetPrice.spatial_normal_position metric positive
    row demand frame opened sr sd sf x hx J K hR hP (k+1) hk) (pow_nonneg nonneg _)

/-- Row and kernel parts of the original varying forcing in the spatial
coordinate. Their sum is the original forcing on every stress, so the
row part has a direct bound by its kernel complement and the full input. -/
theorem FullMeanReaderJetPrice.spatial_demand_parts {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) {Ω : Set X} (opened : IsOpen Ω)
    (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω) (x : X) (hx : x∈Ω)
    (J : ℕ) (K : ℝ) (hR : FullMetricRowJetPrice metric J K (row x))
    (hP : FullMeanReaderJetPrice metric J K (row x)) (k : ℕ) (hk : k≤J) :
    let a := fun z => fullRowDemand metric (row z) (demand z)
    let b := fun z => fullKernelDemand metric (row z) (demand z)
    let fee := spatialMeanReaderFee row demand x J k K
    iteratedFDeriv ℝ k a x+iteratedFDeriv ℝ k b x=iteratedFDeriv ℝ k demand x ∧
    ‖iteratedFDeriv ℝ k a x‖≤‖iteratedFDeriv ℝ k demand x‖+fee ∧
      ‖iteratedFDeriv ℝ k b x‖≤fee := by
  intro a b fee
  let U := {F : S₁→L[ℝ] N₁ | Surjective F}
  let V := Ω∩row ⁻¹' U
  have openedV : IsOpen V := isOpen_spatial_operator_domain row opened
    CriticalEmbedding.Stress.isOpen_surjective_finite_target sr.continuousOn
  have hv : x∈V := ⟨hx,hR.1⟩
  have sub : V⊆Ω := fun _ h => h.1
  have smooth := fullDemandParts_smoothOn metric positive row demand (sr.mono sub)
    (sd.mono sub) (fun _ h => h.2)
  have eq : a=demand-b := funext fun z => eq_sub_iff_add_eq.mpr (fullDemandParts_sum metric (row z) (demand z))
  have dz : ContDiffAt ℝ k demand x := (sd.contDiffAt (opened.mem_nhds hx)).of_le (by simp)
  have bz : ContDiffAt ℝ k b x := (smooth.2.contDiffAt (openedV.mem_nhds hv)).of_le (by simp)
  have identity : iteratedFDeriv ℝ k a x=iteratedFDeriv ℝ k demand x-iteratedFDeriv ℝ k b x := by
    rw [eq,iteratedFDeriv_sub_apply dz bz]
  have bound := (FullMeanReaderJetPrice.spatial metric positive row demand opened sr sd x hx J K hR hP k hk).2.2.2
  refine ⟨eq_sub_iff_add_eq.mp identity,?_,bound⟩
  rw [identity]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl bound)

/-- The two full demands of a spatially weighted chart are priced with
the same previously bought K. All derivatives of its actual local weight
are retained in the product rule. -/
def spatialWeightedDemandFee {X A S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup S] [NormedSpace ℝ S]
    (row : X→A) (demand : X→StrongDual ℝ S) (weight : X→ℝ) (x : X)
    (J k : ℕ) (K : ℝ) : ℝ :=
  ∑ i∈Finset.range (k+1),(k.choose i:ℝ)*‖iteratedFDeriv ℝ i weight x‖*
    (‖iteratedFDeriv ℝ (k-i) demand x‖+spatialMeanReaderFee row demand x J (k-i) K)

theorem FullMeanReaderJetPrice.weighted_spatial_demand_parts
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁,Q≠0→0<metric Q Q)
    (row : X→S₁→L[ℝ] N₁) (demand : X→StrongDual ℝ S₁) (weight : X→ℝ)
    {Ω : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω) (sd : ContDiffOn ℝ ∞ demand Ω)
    (sw : ContDiffOn ℝ ∞ weight Ω) (x : X) (hx : x∈Ω) (J : ℕ) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (k : ℕ) (hk : k≤J) :
    let a := fun z => fullRowDemand metric (row z) (demand z)
    let b := fun z => fullKernelDemand metric (row z) (demand z)
    let fee := spatialWeightedDemandFee row demand weight x J k K
    ‖iteratedFDeriv ℝ k (fun z => weight z • a z) x‖≤fee ∧
      ‖iteratedFDeriv ℝ k (fun z => weight z • b z) x‖≤fee := by
  intro a b fee
  let U := {F : S₁→L[ℝ] N₁ | Surjective F}
  let V := Ω∩row ⁻¹' U
  have ov : IsOpen V := isOpen_spatial_operator_domain row opened
    CriticalEmbedding.Stress.isOpen_surjective_finite_target sr.continuousOn
  have hv : x∈V := ⟨hx,hR.1⟩
  have sub : V⊆Ω := fun _ h => h.1
  have smooth := fullDemandParts_smoothOn metric positive row demand (sr.mono sub) (sd.mono sub) (fun _ h => h.2)
  have both (l : ℕ) (hl : l≤k) := FullMeanReaderJetPrice.spatial_demand_parts
    metric positive row demand opened sr sd x hx J K hR hP l (hl.trans hk)
  have buy (part : X→StrongDual ℝ S₁) (sp : ContDiffOn ℝ ∞ part V)
      (hprior : ∀ l≤k,‖iteratedFDeriv ℝ l part x‖≤
        ‖iteratedFDeriv ℝ l demand x‖+spatialMeanReaderFee row demand x J l K) :
      ‖iteratedFDeriv ℝ k (fun z => weight z • part z) x‖≤fee := by
    have pr := norm_iteratedFDerivWithin_smul_le (sw.mono sub) sp ov.uniqueDiffOn hv
      (by simp : (k:ℕ∞ω)≤∞)
    rw [iteratedFDerivWithin_of_isOpen k ov hv] at pr
    apply pr.trans
    apply Finset.sum_le_sum
    intro i _
    rw [iteratedFDerivWithin_of_isOpen i ov hv,iteratedFDerivWithin_of_isOpen (k-i) ov hv]
    exact mul_le_mul_of_nonneg_left (hprior (k-i) (Nat.sub_le _ _)) (mul_nonneg (by positivity) (norm_nonneg _))
  exact ⟨buy a smooth.1 (fun l hl => (both l hl).2.1),
    buy b smooth.2 (fun l hl => (both l hl).2.2.trans (le_add_of_nonneg_left (norm_nonneg _)))⟩

theorem norm_material_dilated_jet {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (x : X) (v : {s : ℝ // 0<s}) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun t : X => f (x + (v:ℝ) • t)) 0‖ =
      (v:ℝ)^k*‖iteratedFDeriv ℝ k f x‖ := by
  have eq := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f x
    (T:=(v:ℝ)⁻¹) (inv_ne_zero v.property.ne') k (0:X)
  simpa only [inv_inv,smul_zero,add_zero,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg v.property.le k)] using congrArg norm eq

theorem bounded_material_dilated_jet {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) {B : Set X} {x : X} (obs : x ∈ B) {v : {s : ℝ // 0<s}} {J : ℕ} {A : ℝ}
    (jets : WeightedJetBound J v B f A) (l : ℕ) (hl : l ≤ J) :
    ‖iteratedFDeriv ℝ l (fun t : X => f (x + (v:ℝ) • t)) 0‖ ≤ A :=
  (norm_material_dilated_jet f x v l).trans_le (jets.2 l hl x obs)

private theorem demand_binomial_sum (a b : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * a^i * b^(k-i)) = (a+b)^k := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Bound the two product rules on already rescaled fields. The outer sum retains
the order assigned to the weight and the order left for the moving row. -/
private theorem bounded_spatial_demand_fee {X A S : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup S] [NormedSpace ℝ S] (row : X → A) (demand : X → StrongDual ℝ S)
    (weight : X → ℝ) (x : X) (J k : ℕ) (hk : k ≤ J) {K R «D» W : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hD : 0 ≤ «D») (hW : 0 ≤ W)
    (rj : ∀ l ≤ J, ‖iteratedFDeriv ℝ l row x‖ ≤ R)
    (dj : ∀ l ≤ J, ‖iteratedFDeriv ℝ l demand x‖ ≤ «D»)
    (wj : ∀ l ≤ J, ‖iteratedFDeriv ℝ l weight x‖ ≤ W) :
    let H := 1 + ((J : ℝ)+1)*R
    spatialWeightedDemandFee row demand weight x J k K ≤
      W*«D»*(2^J + K*(J.factorial:ℝ)*(2+H)^J) := by
  intro H
  have hH : 1 ≤ H := by
    dsimp [H]
    apply le_add_of_nonneg_right
    positivity
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hS : 0 ≤ spatialRowJetScale row x J :=
    zero_le_one.trans (le_max_left _ _)
  have scale : spatialRowJetScale row x J ≤ H := by
    apply max_le hH
    calc
      _ ≤ ∑ _i ∈ Finset.range (J+1), R := Finset.sum_le_sum fun i hi =>
        rj i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = ((J:ℝ)+1)*R := by simp [nsmul_eq_mul]
      _ ≤ H := le_add_of_nonneg_left zero_le_one
  have inner (l : ℕ) (hl : l ≤ J) :
      spatialMeanReaderFee row demand x J l K ≤ K*(J.factorial:ℝ)*«D»*(H+1)^l := by
    unfold spatialMeanReaderFee
    calc
      _ ≤ ∑ i ∈ Finset.range (l+1), (l.choose i:ℝ) * ((J.factorial:ℝ)*K*H^i) * «D» := by
        apply Finset.sum_le_sum
        intro i hi
        have ij := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hl
        have fac : (i.factorial:ℝ) ≤ (J.factorial:ℝ) := by exact_mod_cast Nat.factorial_le ij
        have coeff := mul_le_mul (mul_le_mul_of_nonneg_right fac hK)
          (pow_le_pow_left₀ hS scale i) (pow_nonneg hS i)
          (mul_nonneg (Nat.cast_nonneg _) hK)
        exact mul_le_mul (mul_le_mul_of_nonneg_left coeff (Nat.cast_nonneg _))
          (dj (l-i) ((Nat.sub_le l i).trans hl)) (norm_nonneg _) (by positivity)
      _ = K*(J.factorial:ℝ)*«D»*(∑ i ∈ Finset.range (l+1), (l.choose i:ℝ)*H^i*(1:ℝ)^(l-i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [one_pow]
        ring
      _ = _ := by rw [demand_binomial_sum]
  unfold spatialWeightedDemandFee
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*W*(«D»+K*(J.factorial:ℝ)*«D»*(H+1)^(k-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have ij := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hk
      have lj := (Nat.sub_le k i).trans hk
      have fee_nonneg : 0 ≤ spatialMeanReaderFee row demand x J (k-i) K := by
        unfold spatialMeanReaderFee
        exact Finset.sum_nonneg fun _ _ => by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left (wj i ij) (Nat.cast_nonneg _))
        (add_le_add (dj (k-i) lj) (inner (k-i) lj))
        (add_nonneg (norm_nonneg _) fee_nonneg) (mul_nonneg (Nat.cast_nonneg _) hW)
    _ = W*«D»*((∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*(1:ℝ)^i*(1:ℝ)^(k-i)) +
        K*(J.factorial:ℝ)*(∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)*(1:ℝ)^i*(H+1)^(k-i))) := by
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, one_pow]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = W*«D»*((2:ℝ)^k + K*(J.factorial:ℝ)*(2+H)^k) := by
      rw [demand_binomial_sum, demand_binomial_sum, show (1:ℝ)+1=2 by norm_num,
        show 1+(H+1)=2+H by ring]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hW hD)
      apply add_le_add (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ 2+H) hk)
        (mul_nonneg hK (Nat.cast_nonneg _))

/-- The two complete demands satisfy a common bound at every original observation
point. The input weight is multiplied into each demand exactly once. Dilation
preserves the row at the center and hence the previously purchased operator price. -/
theorem FullMeanReaderJetPrice.dilated_weighted_demand_parts
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q:S₁, Q≠0 → 0<metric Q Q)
    (row : X → S₁ →L[ℝ] N₁) (demand : X → StrongDual ℝ S₁) (weight : X → ℝ)
    {Ω B : Set X} (opened : IsOpen Ω) (sr : ContDiffOn ℝ ∞ row Ω)
    (sd : ContDiffOn ℝ ∞ demand Ω) (sw : ContDiffOn ℝ ∞ weight Ω)
    (v : {s : ℝ // 0<s}) (J : ℕ) {R «D» W : ℝ}
    (rj : WeightedJetBound J v B row R) (dj : WeightedJetBound J v B demand «D»)
    (wj : WeightedJetBound J v B weight W) (x : X) (hx : x∈Ω) (obs : x∈B) (K : ℝ)
    (hR : FullMetricRowJetPrice metric J K (row x)) (hP : FullMeanReaderJetPrice metric J K (row x))
    (k : ℕ) (hk : k ≤ J) :
    let H := 1 + ((J:ℝ)+1)*R
    let fee := W*«D»*(2^J + K*(J.factorial:ℝ)*(2+H)^J)
    (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z => weight z • fullRowDemand metric (row z) (demand z)) x‖ ≤ fee ∧
    (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z => weight z • fullKernelDemand metric (row z) (demand z)) x‖ ≤ fee := by
  intro H fee
  let φ := fun t : X => x+(v:ℝ) • t
  have φsmooth : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_id.const_smul (v:ℝ))
  have mid : φ 0 = x := by simp [φ]
  have mem : (0:X) ∈ φ ⁻¹' Ω := by
    change φ 0 ∈ Ω
    rwa [mid]
  have r0 : FullMetricRowJetPrice metric J K ((row ∘ φ) 0) := by simpa only [Function.comp_apply, mid] using hR
  have p0 : FullMeanReaderJetPrice metric J K ((row ∘ φ) 0) := by simpa only [Function.comp_apply, mid] using hP
  have old := FullMeanReaderJetPrice.weighted_spatial_demand_parts metric positive
    (row ∘ φ) (demand ∘ φ) (weight ∘ φ) (opened.preimage φsmooth.continuous)
    (sr.comp φsmooth.contDiffOn (fun _ h => h)) (sd.comp φsmooth.contDiffOn (fun _ h => h))
    (sw.comp φsmooth.contDiffOn (fun _ h => h)) 0 mem J K r0 p0 k hk
  have estimated := bounded_spatial_demand_fee (row ∘ φ) (demand ∘ φ) (weight ∘ φ) 0 J k hk
    ((norm_nonneg _).trans hP.1) rj.1 dj.1 wj.1 (bounded_material_dilated_jet row obs rj)
    (bounded_material_dilated_jet demand obs dj) (bounded_material_dilated_jet weight obs wj)
  have pRow := norm_material_dilated_jet
    (fun z => weight z • fullRowDemand metric (row z) (demand z)) x v k
  have pKernel := norm_material_dilated_jet
    (fun z => weight z • fullKernelDemand metric (row z) (demand z)) x v k
  exact ⟨pRow.symm.trans_le (old.1.trans estimated), pKernel.symm.trans_le (old.2.trans estimated)⟩

/-- A first-order output calibration has no terms of order two or above.
On the original ball its zeroth and first terms, including their scale
factors, give a price for the complete calibrated row. -/
theorem weighted_affine_output_row {X E Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ref : X → E →L[ℝ] Y)
    (y : X) (L : X →L[ℝ] Y →L[ℝ] Y) {Ω B : Set X} (opened : IsOpen Ω)
    (smooth : ContDiffOn ℝ ∞ ref Ω) (v : {s : ℝ // 0<s}) (J : ℕ) {R Λ : ℝ}
    (inside : B ⊆ Ω) (ball : B ⊆ Metric.closedBall y (v:ℝ))
    (price : WeightedJetBound J v B ref R) (slope : (v:ℝ)*‖L‖ ≤ Λ) :
    WeightedJetBound J v B
      (fun z => (ContinuousLinearMap.id ℝ Y + L (z-y)).comp (ref z))
      ((1+((J:ℝ)+1)*Λ)*R) := by
  classical
  let A := fun z : X => ContinuousLinearMap.id ℝ Y + L (z-y)
  have hΛ : 0 ≤ Λ := (mul_nonneg v.property.le (norm_nonneg L)).trans slope
  have hR := price.1
  have aSmooth : ContDiff ℝ ∞ A :=
    contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have da : fderiv ℝ A = fun _ => L := by
    funext z
    have hd : HasFDerivAt (fun t : X => t-y) (ContinuousLinearMap.id ℝ X) z :=
      (hasFDerivAt_id z).sub_const y
    have h := (L.hasFDerivAt.comp z hd).const_add (ContinuousLinearMap.id ℝ Y)
    simpa only [A,Function.comp_def,ContinuousLinearMap.comp_id] using h.fderiv
  refine ⟨by positivity,?_⟩
  intro k hk x hx
  have xΩ := inside hx
  have dx : ‖x-y‖ ≤ (v:ℝ) := by simpa only [Metric.mem_closedBall, dist_eq_norm] using ball hx
  have vL : ‖L‖*(v:ℝ) ≤ Λ := by rw [mul_comm]; exact slope
  have a0 : ‖iteratedFDeriv ℝ 0 A x‖ ≤ 1+Λ := by
    rw [norm_iteratedFDeriv_zero]
    exact (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      ((L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left dx (norm_nonneg _)).trans
        vL)))
  have a1 : (v:ℝ)^1 * ‖iteratedFDeriv ℝ 1 A x‖ ≤ Λ := by
    simpa only [norm_iteratedFDeriv_one, da, pow_one] using slope
  have az (i : ℕ) (hi : 2 ≤ i) : ‖iteratedFDeriv ℝ i A x‖=0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
    rw [← norm_iteratedFDeriv_fderiv, da, iteratedFDeriv_const_of_ne (by omega : m≠0), Pi.zero_apply, norm_zero]
  have prod := (ContinuousLinearMap.compL ℝ E Y Y).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    aSmooth.contDiffOn smooth opened.uniqueDiffOn xΩ (by simp : (k:ℕ∞ω) ≤ ∞)
    (ContinuousLinearMap.norm_compL_le ℝ E Y Y)
  rw [iteratedFDerivWithin_of_isOpen k opened xΩ] at prod
  let fee0 := (1+Λ)*R
  let fee1 := (k:ℝ)*Λ*R
  calc
    (v:ℝ)^k * ‖iteratedFDeriv ℝ k (fun z => (A z).comp (ref z)) x‖
        ≤ (v:ℝ)^k * _ := mul_le_mul_of_nonneg_left prod (pow_nonneg v.property.le _)
    _ ≤ ∑ i ∈ Finset.range (k+1), ((if i=0 then fee0 else 0)+(if i=1 then fee1 else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hmem
      have ik := Nat.le_of_lt_succ (Finset.mem_range.mp hmem)
      rw [iteratedFDerivWithin_of_isOpen i opened xΩ, iteratedFDerivWithin_of_isOpen (k-i) opened xΩ]
      have split : (v:ℝ)^k=(v:ℝ)^i*(v:ℝ)^(k-i) := by
        rw [←pow_add, show i+(k-i)=k by omega]
      rw [split]
      calc
        _ = (k.choose i:ℝ)*((v:ℝ)^i * ‖iteratedFDeriv ℝ i A x‖) *
            ((v:ℝ)^(k-i)*‖iteratedFDeriv ℝ (k-i) ref x‖) := by ring
        _ ≤ _ := by
          have hn (j : ℕ) : 0 ≤ (v:ℝ)^j * ‖iteratedFDeriv ℝ j ref x‖ :=
            mul_nonneg (pow_nonneg v.property.le j) (norm_nonneg _)
          by_cases zero : i=0
          · subst i
            simpa [fee0] using mul_le_mul a0 (price.2 k hk x hx) (hn k) (add_nonneg zero_le_one hΛ)
          by_cases one : i=1
          · subst i
            simpa [fee1] using mul_le_mul
              (mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg k))
              (price.2 (k-1) ((Nat.sub_le _ _).trans hk) x hx) (hn (k-1)) (mul_nonneg (Nat.cast_nonneg k) hΛ)
          · simp [zero,one,az i (by omega)]
    _ = fee0+(if 1∈Finset.range (k+1) then fee1 else 0) := by
      simp [Finset.sum_add_distrib]
    _ ≤ fee0+fee1 := by
      refine add_le_add le_rfl ?_
      split
      · exact le_rfl
      · dsimp [fee1]; positivity
    _ ≤ (1+((J:ℝ)+1)*Λ)*R := by
      have bigger : (k:ℝ)*Λ ≤ (J:ℝ)*Λ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hΛ
      calc
        _ = (1+Λ+(k:ℝ)*Λ)*R := by dsimp [fee0,fee1]; ring
        _ ≤ (1+Λ+(J:ℝ)*Λ)*R := mul_le_mul_of_nonneg_right (add_le_add le_rfl bigger) hR
        _ = _ := by ring

/-- A calibrated row determines the entire affine slope via the right inverse
of the reference row. Only first derivatives of the measured row at the
center occur here. The higher spatial jets are those of the actual reference. -/
theorem weighted_calibrated_row_of_measured_jet {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (ref measured : X → S₁ →L[ℝ] N₁) (y : X) (L : X →L[ℝ] N₁ →L[ℝ] N₁)
    {Ω B : Set X} (opened : IsOpen Ω) (smooth : ContDiffOn ℝ ∞ ref Ω)
    (v : {s : ℝ // 0<s}) (J : ℕ) {K R M : ℝ} (hy : y∈B)
    (inside : B⊆Ω) (ball : B⊆Metric.closedBall y (v:ℝ))
    (price : WeightedJetBound (max 1 J) v B ref R)
    (early : FullMetricRowJetPrice metric J K (ref y))
    (first : (v:ℝ)*‖fderiv ℝ measured y‖ ≤ M)
    (jets : fderiv ℝ (fun z => (ContinuousLinearMap.id ℝ N₁ + L (z-y)).comp (ref z)) y =
      fderiv ℝ measured y) :
    let inv := metricRowRightInverse metric (ref y)
    (∀ ξ, L ξ = ((fderiv ℝ measured y - fderiv ℝ ref y) ξ).comp inv) ∧
    WeightedJetBound J v B (fun z => (ContinuousLinearMap.id ℝ N₁ + L (z-y)).comp (ref z))
      ((1+((J:ℝ)+1)*((M+R)*K))*R) := by
  intro inv
  let A := fun z : X => ContinuousLinearMap.id ℝ N₁ + L (z-y)
  let D₁ := fderiv ℝ measured y - fderiv ℝ ref y
  have idy : A y = ContinuousLinearMap.id ℝ N₁ := by simp [A]
  have dy : HasFDerivAt (fun z : X => z-y) (ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_id y).sub_const y
  have aJet : HasFDerivAt A L y := by
    simpa only [A,Function.comp_def,ContinuousLinearMap.comp_id] using
      (L.hasFDerivAt.comp y dy).const_add (ContinuousLinearMap.id ℝ N₁)
  have refJet := (smooth.contDiffAt (opened.mem_nhds (inside hy))).differentiableAt (by simp)
  have deriv := (aJet.clm_comp refJet.hasFDerivAt).fderiv
  have exactSlope (ξ : X) : L ξ = (D₁ ξ).comp inv := by
    ext w
    have atVector := congrArg (fun m : X →L[ℝ] S₁ →L[ℝ] N₁ => m ξ (inv w))
      (jets.symm.trans deriv)
    change fderiv ℝ measured y ξ (inv w) =
      A y (fderiv ℝ ref y ξ (inv w)) + L ξ (ref y (inv w)) at atVector
    rw [idy,ContinuousLinearMap.id_apply,early.2.1 w] at atVector
    change L ξ w=fderiv ℝ measured y ξ (inv w)-fderiv ℝ ref y ξ (inv w)
    rw [atVector]
    abel
  refine ⟨exactSlope,?_⟩
  have bound : ‖L‖ ≤ ‖D₁‖ * ‖inv‖ := by
    apply L.opNorm_le_bound (by positivity)
    intro ξ
    calc
      ‖L ξ‖ = ‖(D₁ ξ).comp inv‖ := congrArg norm (exactSlope ξ)
      _ ≤ ‖D₁ ξ‖*‖inv‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖D₁‖*‖ξ‖)*‖inv‖ := mul_le_mul_of_nonneg_right (D₁.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have refFirst : (v:ℝ)*‖fderiv ℝ ref y‖ ≤ R := by
    simpa only [pow_one, norm_iteratedFDeriv_one] using price.2 1 (le_max_left _ J) y hy
  have ds : (v:ℝ)*‖D₁‖ ≤ M+R := by
    calc
      _ ≤ (v:ℝ)*(‖fderiv ℝ measured y‖+‖fderiv ℝ ref y‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le (fderiv ℝ measured y) (fderiv ℝ ref y)) v.property.le
      _ ≤ _ := by rw [mul_add]; exact add_le_add first refFirst
  apply weighted_affine_output_row ref y L opened smooth v J inside ball
    ⟨price.1,fun k hk => price.2 k (hk.trans (le_max_right 1 J))⟩
  calc
    _ ≤ (v:ℝ)*(‖D₁‖*‖inv‖) := mul_le_mul_of_nonneg_left bound v.property.le
    _ = ((v:ℝ)*‖D₁‖)*‖inv‖ := (mul_assoc _ _ _).symm
    _ ≤ (M+R)*K := mul_le_mul ds early.2.2.1 (norm_nonneg inv) ((mul_nonneg v.property.le (norm_nonneg D₁)).trans ds)

section FrozenProjectionPrice

open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.FirstJetClass
  CriticalEmbedding.Installation.NativeAccelerationJets GlobalEmbedding.NormalPolar

/-- The first-jet coercivity and the weighted price of the *actual first
derivative* buy the normal projector before either the width or the frozen
normal frame is chosen. The samples need not be open. -/
theorem exists_weighted_frozen_projection_price (n₁ p₁ J : ℕ) (a P : ℝ) (ha : 0<a) (hP : 0≤P) :
    ∃ C>0,∀ (v : {s:ℝ // 0<s}) (Ω B : Set (E n₁)) (opened : IsOpen Ω) (inside : B⊆Ω)
      (F : E n₁ → E p₁), ContDiffOn ℝ ∞ F Ω →
      (∀ z∈Ω,Injective (fderiv ℝ F z)) →
      (∀ z∈B,∀ t:E n₁,a*‖t‖≤‖fderiv ℝ F z t‖) →
      WeightedJetBound J v B (fderiv ℝ F) P →
      JetBudget J v Ω B (fun z => (firstJetNormal (fderiv ℝ F z)).starProjection) C := by
  classical
  let proj := fun A : E n₁ →L[ℝ] E p₁ => (firstJetNormal A).starProjection
  let family : Set (E n₁ →L[ℝ] E p₁) := firstJets P a
  have compact : IsCompact family := isCompact_firstJets P a
  have each (k : ℕ) : ∃ C>0,∀ A∈family,‖iteratedFDeriv ℝ k proj A‖ ≤ C := by
    have continuous : ContinuousOn (iteratedFDeriv ℝ k proj) family := by
      intro A haA
      exact ((UniformPolar.contDiffAt_normalProjection A a ha haA.2).continuousAt_iteratedFDeriv
        (by simp)).continuousWithinAt
    obtain ⟨C,bound⟩ := compact.exists_bound_of_continuousOn continuous
    exact ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),fun A h => (bound A h).trans (le_max_left _ _)⟩
  choose c positive bound using each
  let total := ∑ i ∈ Finset.range (J+1),c i
  have term {i : ℕ} (hi : i ≤ J) : c i ≤ total :=
    Finset.single_le_sum (fun i _ => (positive i).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have ht : 0<total := (positive 0).trans_le (term (Nat.zero_le J))
  let H := 1+P
  have hH : 1≤H := le_add_of_nonneg_right hP
  have hH₀ : 0<H := zero_lt_one.trans_le hH
  refine ⟨(J.factorial:ℝ)*total*H^J,by positivity,?_⟩
  intro v Ω B opened inside F sF inject lower budget
  let A := fderiv ℝ F
  have smooth : ContDiffOn ℝ ∞ A Ω := sF.fderiv_of_isOpen opened (m:=∞) (by simp)
  have sProj : ContDiffOn ℝ ∞ (proj ∘ A) Ω := smooth_normed_frame_normal_projection A smooth inject
  refine ⟨sProj.of_le (by simp),by positivity,?_⟩
  intro k hk x hx
  have xΩ := inside hx
  have atA : A x ∈ family := ⟨by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using budget.2 0 (Nat.zero_le J) x hx, lower x hx⟩
  let φ := fun t : E n₁ => x + (v:ℝ) • t
  have center : φ 0=x := by simp [φ]
  have sφ : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_id.const_smul (v:ℝ))
  have inner : ContDiffAt ℝ k (A ∘ φ) 0 := by
    have h : ContDiffAt ℝ ∞ A (φ 0) := by rw [center]; exact smooth.contDiffAt (opened.mem_nhds xΩ)
    exact (h.comp 0 sφ.contDiffAt).of_le (by simp)
  have outer : ContDiffAt ℝ k proj ((A ∘ φ) 0) := by
    rw [Function.comp_apply,center]
    exact (UniformPolar.contDiffAt_normalProjection _ a ha atA.2).of_le (by simp)
  have op (i : ℕ) (hi : i≤k) : ‖iteratedFDeriv ℝ i proj ((A ∘ φ) 0)‖≤total := by
    rw [Function.comp_apply,center]
    exact (bound i _ atA).trans (term (hi.trans hk))
  have jet (i : ℕ) (pos : 1 ≤ i) (hi : i≤k) : ‖iteratedFDeriv ℝ i (A ∘ φ) 0‖≤H^i := by
    have paid := bounded_material_dilated_jet A hx budget i (hi.trans hk)
    have step : H≤H^i := by simpa only [pow_one] using (pow_le_pow_right₀ hH pos)
    exact paid.trans ((le_add_of_nonneg_left zero_le_one : P≤H).trans step)
  have comp := NativeJointFrameJets.local_comp_bound k proj (A ∘ φ) 0 total H outer inner op jet
  calc
    _ = ‖iteratedFDeriv ℝ k (proj ∘ (A ∘ φ)) 0‖ :=
      (norm_material_dilated_jet (proj ∘ A) x v k).symm
    _ ≤ (k.factorial:ℝ)*total*H^k := comp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) ht.le)
      (pow_le_pow_right₀ hH hk) (pow_nonneg hH₀.le _) (by positivity)

private theorem budget_frozen_column {n₁ p₁ J : ℕ} (v : {s:ℝ // 0<s}) {Ω B : Set (E n₁)}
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
    (opened : IsOpen Ω) (inside : B⊆Ω) (v : {s : ℝ // 0<s}) (σ : ℝ)
    (F : E n₁ → E p₁) (sf : ContDiffOn ℝ ∞ F Ω) (u : E p₁) {C H : ℝ} (hH : 0≤H)
    (projector : JetBudget J v Ω B (fun z => (firstJetNormal (fderiv ℝ F z)).starProjection) C)
    (curvature : ∀ k≤J,∀ z∈B,(v:ℝ)^k*(|σ⁻¹| * ‖iteratedFDeriv ℝ (k+2) F z‖)≤H) :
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
    rw [spectralJetSmulNorm differentiable (σ⁻¹)]
    simpa only [hess,norm_iteratedFDeriv_fderiv] using curvature k hk z hz
  have normal (z : E n₁) (_ : z∈Ω) : ν z ∈ firstJetNormal (fderiv ℝ F z) := by
    exact (firstJetNormal (fderiv ℝ F z)).starProjection_apply_mem u
  let pair := NewBatch09.normalHessianPair (X:=E n₁) (H:=E p₁)
  have small := NewBatch09.norm_normalHessianPair_le_one (X:=E n₁) (H:=E p₁)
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
    ∃ C>0,∀ (v : {s:ℝ // 0<s}) (Ω B : Set (E n₁)) (op : IsOpen Ω) (inside : B⊆Ω)
      (F : E n₁ → E p₁), ContDiffOn ℝ ∞ F Ω → (∀ z∈Ω,Injective (fderiv ℝ F z)) →
      (∀ z∈B,∀ t:E n₁,a*‖t‖≤‖fderiv ℝ F z t‖) → WeightedJetBound J v B (fderiv ℝ F) P →
      ∀ (σ H : ℝ), 0≤H → (∀ k≤J,∀ z∈B,(v:ℝ)^k*(|σ⁻¹| * ‖iteratedFDeriv ℝ (k+2) F z‖)≤H) →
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
        EuclideanSpace.basisFun_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] <;> rfl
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
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (materialRowInsertion tensor i).opNorm_nonneg hR),?_⟩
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
  simpa only [iteratedFDerivWithin_of_isOpen k op (inside hx),f,Function.comp_apply,emit] using sum

/-- The reference-row price in the affine calibration is paid from the
actual first derivative and normalized higher derivatives of F. The
isomorphism of stress coordinates, every native output label, and the
original observation set are preserved. -/
theorem exists_calibrated_material_row_price {n₁ p₁ q₁ : ℕ} {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n₁)) (J : ℕ) (a P : ℝ) (ha : 0<a) (hP : 0≤P) :
    let I := max 1 J
    ∃ C>0,∀ (v : {s:ℝ // 0<s}) (Ω B : Set (E n₁)) (op : IsOpen Ω) (inside : B⊆Ω)
      (F : E n₁→E p₁), ContDiffOn ℝ ∞ F Ω → (∀ z∈Ω,Injective (fderiv ℝ F z)) →
      (∀ z∈B,∀ t:E n₁,a*‖t‖≤‖fderiv ℝ F z t‖) → WeightedJetBound I v B (fderiv ℝ F) P →
      ∀ (σ H : ℝ), 0≤H → (∀ k≤I,∀ z∈B,(v:ℝ)^k*(|σ⁻¹| * ‖iteratedFDeriv ℝ (k+2) F z‖)≤H) →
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
  have sh' : ContDiffOn ℝ ∞ H Ω:=sh.const_smul (μ⁻¹)
  have contract := NewBatch09.norm_normalHessianPair_le_one (X:=E n₁) (H:=E p₁)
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
    rw [show H=μ⁻¹ • hess from rfl,spectralJetSmulNorm reg (μ⁻¹),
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
      rw [mul_assoc ((2:ℝ)^J) (‖u‖*C) (max H₁ 1)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk)
        (mul_nonneg r0 (h₁.trans (le_max_left H₁ (1:ℝ))))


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
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] <;> rfl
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
      _≤(v:ℝ)^k*(‖emit i‖*‖iteratedFDeriv ℝ k (forms i) x‖):=mul_le_mul_of_nonneg_left bound (pow_nonneg v.property.le k)
      _=‖emit i‖*((v:ℝ)^k*‖iteratedFDeriv ℝ k (forms i) x‖):=by ring
      _≤_:=mul_le_mul_of_nonneg_left (sl i) (emit i).opNorm_nonneg
  have sum:=NewBatch08.weighted_finset_sum_jet_le Finset.univ op.uniqueDiffOn (inside hx) f
    (fun i _=>(((emit i).contDiff.comp_contDiffOn (sm i)) x (inside hx)).of_le ord) v.property.le
    (fun i=>‖emit i‖*fee) (fun i _=>by simpa only [iteratedFDerivWithin_of_isOpen k op (inside hx)] using jet i)
  rw [assembled]
  simpa only [iteratedFDerivWithin_of_isOpen k op (inside hx)] using sum

end FrozenProjectionPrice


/-- Uniform comparison of two kernels around a compact family of surjections.
The pivot is fixed for each neighborhood. Pulling the perturbed direction back
to that pivot covers the entire perturbed unit sphere. The return graph lands
in the kernel at exactly the requested nominal parameter. -/
theorem compact_kernel_sphere_approximation
    (K : Set (S₁→L[ℝ] N₁)) (compact : IsCompact K) (onto : ∀ C∈K,Surjective C)
    (ε₁ : ℝ) (pos : 0<ε₁) :
    ∃ δ₁>0,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ → ∀ v∈F.ker,‖v‖=1 →
      ∃ u∈C.ker,‖u‖=1 ∧ ‖v-u‖<ε₁ := by
  classical
  have patch (i : K) : ∃ r>0,∀ A∈Metric.ball i.val r,
      (rankQBlockA i.val A).IsInvertible ∧ ∀ σ : i.val.ker,‖σ‖=1 →
        ‖normalizedStressGraph i.val A σ-(σ:S₁)‖<ε₁/2 := by
    have hi : (rankQBlockA i.val i.val).IsInvertible := by
      rw [rankQBlockA_self]
      exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
    have piv := ((rankQBlockA_contDiff i.val).continuous.continuousAt (x:=i.val)).tendsto.eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hi)
    have «near» := piv.and (normalizedStressGraph_uniform_near_self i.val (half_pos pos))
    obtain ⟨r,hr,good⟩ := Metric.mem_nhds_iff.mp «near»
    exact ⟨r,hr,good⟩
  choose radius positive good using patch
  let U := fun i : K => Metric.ball i.val (radius i/2)
  have cover : K⊆⋃ i : K,U i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos (positive _))⟩
  obtain ⟨I,sub⟩ := compact.elim_finite_subcover U (fun _ => Metric.isOpen_ball) cover
  obtain ⟨δ,hδ,small⟩ := positive_floor_on_finset (fun i => radius i/2)
    (fun i => half_pos (positive i)) I
  refine ⟨δ,hδ,?_⟩
  intro C hC F close v hv unit
  obtain ⟨i,hi,Cin⟩ := mem_iUnion₂.mp (sub hC)
  have dC : dist C i.val<radius i/2 := Metric.mem_ball.mp Cin
  have dF : dist F i.val<radius i := by
    calc
      _ ≤ dist F C+dist C i.val := dist_triangle F C i.val
      _ < radius i/2+radius i/2 :=
        add_lt_add_of_le_of_lt ((show dist F C≤δ by simpa only [dist_eq_norm] using close).trans (small i hi)) dC
      _ = radius i := add_halves _
  obtain ⟨hFc,fc⟩ := good i F (Metric.mem_ball.mpr dF)
  obtain ⟨hCc,cc⟩ := good i C (Metric.mem_ball.mpr (dC.trans (half_lt_self (positive i))))
  obtain ⟨s,hs,eqv⟩ := normalizedStressGraph_surjective i.val F hFc v hv unit
  let u := normalizedStressGraph i.val C s
  have nz : s≠0 := by
    intro z
    rw [z,norm_zero] at hs
    exact zero_ne_one hs
  refine ⟨u,normalizedStressGraph_mem i.val C (onto i.val i.property) hCc s,
    normalizedStressGraph_norm i.val C nz,?_⟩
  have dv : ‖v-(s:S₁)‖<ε₁/2 := by rw [←eqv]; exact fc s hs
  have du : ‖(s:S₁)-u‖<ε₁/2 := by rw [norm_sub_rev]; exact cc s hs
  calc
    ‖v-u‖ ≤ ‖v-(s:S₁)‖+‖(s:S₁)-u‖ := by simpa only [dist_eq_norm] using dist_triangle v (s:S₁) u
    _ < ε₁/2+ε₁/2 := add_lt_add dv du
    _ = ε₁ := add_halves _

/-- Radial normalization in a varying prescribed metric. The Euclidean
unit direction is the argument of the Schur graph, while the returned
vector has energy one in the metric at the same material base. -/
def energyUnitRadial {X : Type*} (energy : X×S₁→ℝ) (x : X) (v : S₁) : S₁ :=
  (Real.sqrt (energy (x,v)))⁻¹ • v

private theorem energyUnitRadial_one {X : Type*} (energy : X×S₁→ℝ) (x : X) (v : S₁)
    (pos : 0<energy (x,v)) (scale : ∀ r : ℝ,energy (x,r • v)=r*r*energy (x,v)) :
    energy (x,energyUnitRadial energy x v)=1 := by
  let a := Real.sqrt (energy (x,v))
  have ha : a≠0 := (Real.sqrt_pos.mpr pos).ne'
  have sq : a^2=energy (x,v) := Real.sq_sqrt pos.le
  change energy (x,a⁻¹ • v)=1
  rw [scale,←sq]
  field_simp [ha]

private theorem energyUnitRadial_recover {X : Type*} (energy : X×S₁→ℝ) (x : X) (v : S₁)
    (nz : v≠0) (unit : energy (x,v)=1)
    (scale : ∀ r : ℝ,energy (x,r • v)=r*r*energy (x,v)) :
    energyUnitRadial energy x (‖v‖⁻¹ • v)=v := by
  have normpos := norm_pos_iff.mpr nz
  have sc : Real.sqrt (energy (x,‖v‖⁻¹ • v))=‖v‖⁻¹ := by
    rw [scale,unit,mul_one,←sq,Real.sqrt_sq (inv_nonneg.mpr normpos.le)]
  change (Real.sqrt (energy (x,‖v‖⁻¹ • v)))⁻¹ • (‖v‖⁻¹ • v)=v
  rw [sc,inv_inv,smul_smul,mul_inv_cancel₀ normpos.ne',one_smul]

/-- The uniform stress radius remains valid with the varying original
metric at a fixed material point, for every direction of the perturbed
kernel. No basis of either kernel varies in this statement. -/
theorem compact_energy_kernel_approximation
    {X : Type*} [PseudoMetricSpace X] (B : Set X) (compact : IsCompact B)
    (K : Set (S₁→L[ℝ] N₁)) (compactK : IsCompact K) (onto : ∀ C∈K,Surjective C)
    (energy : X×S₁→ℝ) (co : ContinuousOn energy (B ×ˢ univ))
    (positive : ∀ x∈B,∀ v : S₁,v≠0 → 0<energy (x,v))
    (scale : ∀ x∈B,∀ (v : S₁) (r : ℝ),energy (x,r • v)=r*r*energy (x,v))
    (ε₁ : ℝ) (pos : 0<ε₁) :
    ∃ δ₁>0,∀ x∈B,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ → ∀ v∈F.ker,energy (x,v)=1 →
      ∃ u∈C.ker,energy (x,u)=1 ∧ ‖v-u‖<ε₁ := by
  let U := B ×ˢ Metric.sphere (0:S₁) 1
  have kc : IsCompact U := compact.prod (isCompact_sphere _ _)
  have epos (w : X×S₁) (hw : w∈U) : 0<energy w := by
    apply positive w.1 hw.1 w.2
    intro z
    have unit := mem_sphere_zero_iff_norm.mp hw.2
    rw [z,norm_zero] at unit
    exact zero_ne_one unit
  have radial : ContinuousOn (fun w : X×S₁ => energyUnitRadial energy w.1 w.2) U := by
    have econt : ContinuousOn energy U := co.mono (fun w h => ⟨h.1,mem_univ _⟩)
    exact (econt.sqrt.inv₀ (fun w h => (Real.sqrt_pos.mpr (epos w h)).ne')).smul continuous_snd.continuousOn
  have uc := kc.uniformContinuousOn_of_continuous radial
  obtain ⟨η,hη,transfer⟩ := Metric.uniformContinuousOn_iff.mp uc ε₁ pos
  obtain ⟨δ,hδ,«near»⟩ := compact_kernel_sphere_approximation K compactK onto η hη
  refine ⟨δ,hδ,?_⟩
  intro x hx C hC F close v hv unit
  have nz : v≠0 := by
    rintro rfl
    have hz := scale x hx 0 0
    simp only [zero_smul,zero_mul] at hz
    exact zero_ne_one (hz.symm.trans unit)
  let v₁ := ‖v‖⁻¹ • v
  have vu : ‖v₁‖=1 := norm_smul_inv_norm nz
  obtain ⟨u,hu,uu,dist⟩ := «near» C hC F close v₁ (F.ker.smul_mem _ hv) vu
  let u₁ := energyUnitRadial energy x u
  have live : 0<energy (x,u) := epos (x,u) ⟨hx,mem_sphere_zero_iff_norm.mpr uu⟩
  refine ⟨u₁,C.ker.smul_mem _ hu,energyUnitRadial_one energy x u live (scale x hx u),?_⟩
  have vd : Dist.dist (x,v₁) (x,u)<η := by
    change max (Dist.dist x x) (Dist.dist v₁ u)<η
    rw [dist_self,max_eq_right (dist_nonneg:0≤Dist.dist v₁ u),dist_eq_norm]
    exact dist
  have final := transfer (x,v₁) ⟨hx,mem_sphere_zero_iff_norm.mpr vu⟩ (x,u)
    ⟨hx,mem_sphere_zero_iff_norm.mpr uu⟩ vd
  change Dist.dist (energyUnitRadial energy x v₁) u₁<ε₁ at final
  rw [energyUnitRadial_recover energy x v nz unit (scale x hx v),dist_eq_norm] at final
  exact final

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

/-- Differentiating the actual comparison after removing its scalar
multiplier leaves the smoothed displacement in the original native chart.
The equality holds for the entire ambient multilinear maps. -/
theorem normalized_comparison_displacement_jet {n₁ : ℕ} {X I:Type*}
    [TopologicalSpace X] [ChartedSpace (CriticalEmbedding.E n₁) X]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X] [Fintype I]
    (A:BufferedScalarAtlas I n₁ X) (c:I→CriticalEmbedding.E n₁) (s:{u:ℝ // 0<u})
    (m:ℕ) (b μ:ℝ) (hb:0<b) (pos:0<μ) (F W:X→CriticalEmbedding.E (criticalDim n₁))
    (hF:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n₁)) ∞ F)
    (hW:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n₁)) ∞ W)
    (demand:CriticalEmbedding.Correction.Phase1.SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n₁)) (M:=X))
    (i:I) (y:CriticalEmbedding.E n₁) (seen:y∈A.observationSet c s i) (k:ℕ) :
    let U:=A.smoothMap c s m b W
    let e:=A.chart i
    let E₁:=A.nativeCharts c s i
    let pair:=smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff W demand
    let Fbar:=installedPosition F pair.1 ((s:ℝ)*μ)
    let base:=nativePosition (F ∘ (e.symm:CriticalEmbedding.E n₁→X)) (c i) s
    let now:=nativePosition (Fbar ∘ (e.symm:CriticalEmbedding.E n₁→X)) (c i) s
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) now y-iteratedFDeriv ℝ (k+2) base y)=
      iteratedFDeriv ℝ (k+2) (U ∘ (E₁.symm:CriticalEmbedding.E n₁→X)) y := by
  intro U e E₁ pair Fbar base now
  have hu:pair.1=U:=(A.smoothMap_eq_physical c s m hb W).symm
  let w:=U ∘ (E₁.symm:CriticalEmbedding.E n₁→X)
  let offset:=μ • U (e.symm (c i))
  have whole:now=fun z=>base z+μ • w z-offset :=by
    funext z
    change (s:ℝ)⁻¹ • ((F (e.symm (c i+(s:ℝ) • z))+((s:ℝ)*μ) • pair.1 (e.symm (c i+(s:ℝ) • z)))-
      (F (e.symm (c i))+((s:ℝ)*μ) • pair.1 (e.symm (c i))))=
      (s:ℝ)⁻¹ • (F (e.symm (c i+(s:ℝ) • z))-F (e.symm (c i)))+
        μ • U (e.symm (c i+(s:ℝ) • z))-μ • U (e.symm (c i))
    rw [hu]
    simp only [smul_add,smul_sub,smul_smul,←mul_assoc,inv_mul_cancel₀ s.property.ne',one_mul]
    abel
  have target:y∈E₁.target:=nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s seen
  have sw:ContDiffAt ℝ (k+2:ℕ) w y:=
    (((A.smoothMap_contMDiff c s m b hW).contMDiffAt.comp y
      (contMDiffAt_symm_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s)
        target)).contDiffAt).of_le (by simp)
  have sr:ContDiffAt ℝ (k+2:ℕ) (nativeReferenceMap A c s F i) y:=
    (nativeReferenceMap_smooth A c s F hF i y seen).of_le (by simp)
  have center:base=fun z=>nativeReferenceMap A c s F i z-(s:ℝ)⁻¹ • F (e.symm (c i)):=by
    funext z
    exact smul_sub _ _ _
  have sb:ContDiffAt ℝ (k+2:ℕ) base y:=by
    rw [center]
    exact sr.sub contDiffAt_const
  have heq:=added_profile_positive_jet base now w offset μ k sb sw whole.eventuallyEq
  rw [heq,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]

/-- A single atlas price for the normalized curvature change of the
actual smoothed pair. All its quantities are fixed before choosing a
radius, a multiplier, a reached position, a demand or a chart center. -/
theorem exists_normalized_comparison_displacement_price {n₁:ℕ} {X I:Type*}
    [TopologicalSpace X] [ChartedSpace (CriticalEmbedding.E n₁) X]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X] [Fintype I]
    (A:BufferedScalarAtlas I n₁ X) (m J:ℕ) :
    ∃ C>0,∀ (c:I→CriticalEmbedding.E n₁) (s:{u:ℝ // 0<u}), (s:ℝ)≤1 →
      ∀ b:ℝ,0<b → b≤1 → 2*b≤A.radius → ∀ μ:ℝ,0<μ →
      ∀ (F W:X→CriticalEmbedding.E (criticalDim n₁)),
      ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n₁)) ∞ F →
      ∀ hW:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n₁)) ∞ W,
      ∀ demand:CriticalEmbedding.Correction.Phase1.SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n₁)) (M:=X),
      ∀ i y,y∈A.observationSet c s i → ∀ k≤J,
      let e:=A.chart i
      let pair:=smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff W demand
      let Fbar:=installedPosition F pair.1 ((s:ℝ)*μ)
      let base:=nativePosition (F ∘ (e.symm:CriticalEmbedding.E n₁→X)) (c i) s
      let now:=nativePosition (Fbar ∘ (e.symm:CriticalEmbedding.E n₁→X)) (c i) s
      b^(k-1)*‖μ⁻¹ • (iteratedFDeriv ℝ (k+2) now y-iteratedFDeriv ℝ (k+2) base y)‖ ≤
        C*‖A.lowPosition c s W hW‖ := by
  obtain ⟨C,hC,hi⟩:=exists_smoothed_displacement_first_array_gain A m (J+1)
  obtain ⟨Cbase,hC₀,lo⟩:=A.exists_lowPosition_smoothing_bound (F:=CriticalEmbedding.E (criticalDim n₁))
  refine ⟨max Cbase C,lt_of_lt_of_le hC₀ (le_max_left _ _),?_⟩
  intro c s small b hb unit room μ pos F W hF hW demand i y seen k hk e pair Fbar base now
  rw [normalized_comparison_displacement_jet A c s m b μ hb pos F W hF hW demand i y seen k]
  by_cases zero:k=0
  · subst k
    simp only [Nat.zero_sub,pow_zero,one_mul]
    have bound:=lo c s small m b hb room W hW
    exact ((A.lowPosition_norm_le_iff c s _ _ (mul_nonneg hC₀.le (norm_nonneg _))).mp bound i 2
      (by decide) y seen).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have bound:=hi c s small b hb unit room W hW (k+1) (by omega) (by omega) i y seen
    have sub:k+1-2=k-1:=by omega
    rw [sub] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

open Installation.NativeAccelerationJets Installation.TerminalMetricBudget
  Installation.NativeCircleJets Installation.DonorGramJets Convergence.Smoothing
  Installation.PolarGap Installation.FirstJetClass GlobalEmbedding.NormalPolar
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

/-- The early terminal bill and the low-position allowance fix one price for
the positive jets of the actual projected material row. The unrestricted
prefix Hessian enters only the later amplitude ceiling. Order one is
paid even at unit spatial scale. -/
theorem elected_original_frozen_positive_jet_prices {Idx S:Type*} [Fintype Idx]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {q₀:ℕ}
    (tensor:S≃ₗ[ℝ]SymmetricSquare (E n)) (atlas:BufferedScalarAtlas Idx n M)
    (m₀ J:ℕ) (a L bill low columns:ℝ) (positive:0<a)
    (billNN:0≤bill) (lowNN:0≤low) (columnsNN:0≤columns) :
    ∃ price>0,∀ H:ℝ,0≤H → ∃ maxAmplitude>0,
      ∀ (centers:Idx→E n) (s:TerminalMetricBudget.Scale) (small:(s:ℝ)≤1) (β μ:ℝ),
      0<β → β≤1 → 2*β≤atlas.radius → 0<μ → μ≤maxAmplitude →
      ∀ (F W:M→E (criticalDim n)),ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F →
      ∀ hW:ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ W,‖atlas.lowPosition centers s W hW‖≤low →
      ∀ (demand:CriticalEmbedding.Correction.Phase1.SymmetricTensorSection (I:=IM) (M:=M)) (i:Idx)
        (Ω K:Set (E n)) (v:TerminalMetricBudget.Scale),IsOpen Ω → K⊆Ω → K⊆atlas.observationSet centers s i →
        (v:ℝ)≤1 → (J≤1 ∨ (v:ℝ)≤β) →
        let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers s small
        let pair:=smoothedCorrectionPair m₀ β native.part native.chart native.cutoff W demand
        let Fbar:=installedPosition F pair.1 ((s:ℝ)*μ)
        let e:=atlas.chart i
        let prior:=nativePosition (F ∘ (e.symm:E n→M)) (centers i) s
        let fn:=nativePosition (Fbar ∘ (e.symm:E n→M)) (centers i) s
        ContDiffOn ℝ ∞ fn Ω → (∀ x∈Ω,Injective (fderiv ℝ fn x)) →
        (∀ x∈K,fderiv ℝ fn x∈FirstJetClass.firstJets L a) →
        (∀ z∈K,∀ k≤J,‖μ⁻¹ • iteratedFDeriv ℝ (k+2) prior z‖≤bill+1+(if k=0 then H else 1)) →
        ∀ U:E q₀→L[ℝ] E (criticalDim n),‖U‖≤columns →
          let ref:=fun z=>(firstJetNormal (fderiv ℝ fn z)).starProjection.comp U
          let row:=CriticalEmbedding.Convergence.physicalMaterialShapeRow tensor μ fn ref
            (fun _=>ContinuousLinearMap.id ℝ (E q₀))
          ∀ k,0<k → k≤J → ∀ z∈K,(v:ℝ)^k*‖iteratedFDeriv ℝ k row z‖≤price := by
  classical
  obtain ⟨C,hC,comparison⟩:=exists_normalized_comparison_displacement_price atlas m₀ J
  obtain ⟨P,hP,projection⟩:=exists_scaled_normal_projection_jets n (criticalDim n) J a L positive
  let high:=bill+2+C*low
  have hiNN:0≤high:=by dsimp only [high];positivity
  let money:=∑ i:Fin q₀,‖materialRowInsertion tensor i‖*((2:ℝ)^J*(columns*P)*max high 1)
  have moneyNN : 0 ≤ money := Finset.sum_nonneg fun i _ =>
    mul_nonneg (materialRowInsertion tensor i).opNorm_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg columnsNN hP.le))
        (zero_le_one.trans (le_max_right _ _)))
  refine ⟨1+money,by linarith,?_⟩
  intro H hH
  let hess:=bill+1+H+C*low
  have hzNN:0≤hess:=by dsimp only [hess];positivity
  let B:=max hess high*(1+hess)^J
  have hB:0≤B:=mul_nonneg (hzNN.trans (le_max_left _ _)) (pow_nonneg (by linarith) _)
  refine ⟨(1+B)⁻¹,inv_pos.mpr (by linarith),?_⟩
  intro centers s small β μ bp bu buffer pos cap F W hF hW reached demand i Ω K v op inside observed
    unit fit native pair Fbar e prior fn smooth immersion classAt source U bound ref row k hk kJ z hz
  have nativeEq:=smoothedCorrectionPair_eq_physical atlas centers s m₀ bp W demand
  have pay (l:ℕ) (ord:l≤J) (x:E n) (inK:x∈K) :
      β^(l-1)*‖μ⁻¹ • (iteratedFDeriv ℝ (l+2) fn x-iteratedFDeriv ℝ (l+2) prior x)‖≤C*low := by
    have coord : pair.1 = (smoothedCorrectionPair m₀ ((s:ℝ)*β) atlas.part atlas.chart atlas.cutoff W demand).1 :=
      congrArg Prod.fst nativeEq
    dsimp only [fn,Fbar]
    rw [coord]
    exact (comparison centers s small β bp bu buffer μ pos F W hF hW demand i x (observed inK) l ord).trans
      (mul_le_mul_of_nonneg_left reached hC.le)
  have sums (l:ℕ) (x:E n):
      ‖μ⁻¹ • iteratedFDeriv ℝ (l+2) fn x‖≤
        ‖μ⁻¹ • (iteratedFDeriv ℝ (l+2) fn x-iteratedFDeriv ℝ (l+2) prior x)‖+
        ‖μ⁻¹ • iteratedFDeriv ℝ (l+2) prior x‖ := by
    rw [smul_sub]
    calc _ = ‖(μ⁻¹ • iteratedFDeriv ℝ (l+2) fn x-μ⁻¹ • iteratedFDeriv ℝ (l+2) prior x)+
                 μ⁻¹ • iteratedFDeriv ℝ (l+2) prior x‖ := by rw [sub_add_cancel]
         _ ≤ _ := norm_add_le _ _
  have zero (x:E n) (inK:x∈K) : μ⁻¹*‖iteratedFDeriv ℝ 2 fn x‖≤hess := by
    have x₁:=pay 0 (Nat.zero_le _) x inK
    have x₂:=source x inK 0 (Nat.zero_le _)
    have x₃:=sums 0 x
    simp only [Nat.zero_sub,pow_zero,one_mul,Nat.zero_add,if_pos rfl,if_true] at x₁ x₂ x₃
    rw [←Real.norm_of_nonneg (inv_nonneg.mpr pos.le),←norm_smul]
    dsimp only [hess]
    exact x₃.trans ((add_le_add x₁ x₂).trans_eq (add_comm _ _))
  have above (l:ℕ) (lp:0<l) (ord:l≤J) (x:E n) (inK:x∈K) :
      (v:ℝ)^l*(μ⁻¹*‖iteratedFDeriv ℝ (l+2) fn x‖)≤high := by
    let w:ℝ:=(v:ℝ)^l
    have nonneg:0≤w:=pow_nonneg v.property.le _
    have leOne:w≤1:=pow_le_one₀ v.property.le unit
    have gain:w≤β^(l-1):=by
      rcases fit with lowOrder | byWidth
      · have single:l=1:=by omega
        simp only [w,single,Nat.sub_self,pow_zero,pow_one]
        exact unit
      · exact (pow_le_pow_left₀ v.property.le byWidth l).trans
          (pow_le_pow_of_le_one bp.le bu (Nat.sub_le _ _))
    have x₁: w*‖μ⁻¹ • (iteratedFDeriv ℝ (l+2) fn x-iteratedFDeriv ℝ (l+2) prior x)‖≤C*low :=
      (mul_le_mul_of_nonneg_right gain (norm_nonneg _)).trans (pay l ord x inK)
    have x₂:w*‖μ⁻¹ • iteratedFDeriv ℝ (l+2) prior x‖≤bill+2 :=
      (mul_le_of_le_one_left (norm_nonneg _) leOne).trans (by
        have h:=source x inK l ord
        rw [if_neg lp.ne'] at h
        linarith only [h])
    have x₃:=mul_le_mul_of_nonneg_left (sums l x) nonneg
    rw [mul_add] at x₃
    rw [←Real.norm_of_nonneg (inv_nonneg.mpr pos.le),←norm_smul]
    dsimp only [high]
    change w*_≤_
    linarith only [x₁,x₂,x₃]
  have smallAmplitude:μ*(1+B)≤1:=(le_div_iff₀ (by linarith : 0<1+B)).mp (by simpa only [one_div] using cap)
  have scaled:(v:ℝ)*μ*max hess high*(1+hess)^J≤1:=by
    calc _ = (v:ℝ)*(μ*B):=by dsimp only [B];ring
         _ ≤ μ*B:=mul_le_of_le_one_left (mul_nonneg pos.le hB) unit
         _ ≤ 1:=by nlinarith only [smallAmplitude,pos]
  have covered:=projection v Ω K op inside fn smooth immersion classAt μ hess high pos hzNN hiNN scaled zero above
  have paid:=frozen_material_positive_jets tensor v op inside fn smooth μ hess high P pos hzNN hiNN
    covered zero above U columns bound k hk kJ z hz
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k row z‖≤1+money
  exact paid.trans (by change money≤1+money; linarith)

end UnitKernelTransport
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpectralLemmas
