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
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.PriceLemmas
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
section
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



end UnitKernelTransport

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2400000

section NativeComparisonPrices

open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
  CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Installation.PolarGap
  CriticalEmbedding.Installation.FirstJetClass GlobalEmbedding.Offline GlobalEmbedding.NormalPolar

/-- The tables of the same reached state pay, on every admitted observation,
the normalized first array and normalized higher curvature. The purchased
grade must include the order one above the desired row order. -/
theorem normalized_native_shape_budget_at_source_order {n₁ : ℕ} {X₁ ι₁ : Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype ι₁]
    (atlas : BufferedScalarAtlas ι₁ n₁ X₁) (c : ι₁ → E n₁) (s : {r:ℝ // 0<r}) (small : (s:ℝ)≤1)
    (blocks : ℕ→TransferBlock) (g : Reference.Draft.Metric n₁ X₁) (F : X₁→E (criticalDim n₁))
    (μ L α low : ℝ) (stage : ℕ) (state : PhysicalIterationState (n:=n₁) (M:=X₁))
    (order : ℕ) (paid : PhysicalCorrectionOrderAt atlas c s blocks g F μ L α low stage order state)
    (m : ℕ) (grade : m+1 ≤ order) (v : {r:ℝ // 0<r})
    (unit : (v:ℝ) ≤ 1) (fit : m≤1 ∨ (v:ℝ) ≤ state.width*state.amplitude^(blocks stage).ε)
    (i : ι₁) (B : Set (E n₁)) (observed : B ⊆ atlas.observationSet c s i) :
    let w := state.width*state.amplitude^(blocks stage).ε
    let σ := (s:ℝ)*μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
    let pair := smoothedCorrectionPair (blocks stage).grade w native.part native.chart native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ
    let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : E n₁→X₁)) (c i) s
    let T := fderiv ℝ fn
    let P := max L 1
    (∀ x∈B,T x∈firstJets L α) ∧ WeightedJetBound m v B T P ∧
    (∀ k≤m,∀ x∈B,(v:ℝ)^k*(|μ⁻¹| * ‖iteratedFDeriv ℝ (k+2) fn x‖)≤|μ⁻¹| * P) := by
  intro w σ current demand native pair Fbar fn T P
  have tables := paid.native_source small
  have atSample (x : E n₁) (hx : x∈B) := tables.2.2 i x (observed hx)
  have hP : 0≤P := zero_le_one.trans (le_max_right _ _)
  have source {t : ℕ} (ord : t≤m+1) (ht : t ≤ order) (x : E n₁) (hx : x∈B) :
      (v:ℝ)^(t-1)*‖iteratedFDeriv ℝ t T x‖ ≤ P := by
    by_cases smallOrder : t≤2
    · have bound : ‖iteratedFDeriv ℝ t T x‖≤L := (atSample x hx).2.1 t smallOrder
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le unit)).trans
        (bound.trans (le_max_left _ _))
    · have within : (v:ℝ) ≤ w := fit.resolve_left (by omega)
      have bound := (atSample x hx).2.2.1 t (by omega) ht
      exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le within (t-1))
        (norm_nonneg _)).trans bound).trans (le_max_right _ _)
  refine ⟨fun x hx => (atSample x hx).1,⟨hP,?_⟩,?_⟩
  · intro k hk x hx
    have exponent : (v:ℝ)^k ≤ (v:ℝ)^(k-1) :=
      pow_le_pow_of_le_one v.property.le unit (Nat.sub_le _ _)
    exact (mul_le_mul_of_nonneg_right exponent (norm_nonneg _)).trans
      (source (by omega) (by omega : k ≤ order) x hx)
  · intro k hk x hx
    have fromTable := source (by omega) (by omega : k+1 ≤ order) x hx
    have h : (v:ℝ)^k*‖iteratedFDeriv ℝ (k+2) fn x‖ ≤ P := by
      simpa only [T,norm_iteratedFDeriv_fderiv,Nat.add_sub_cancel] using fromTable
    calc
      _ = |μ⁻¹| * ((v:ℝ)^k*‖iteratedFDeriv ℝ (k+2) fn x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- The analytic comparison already contains the correction-order table through the next
output grade. The two stored components are in the reverse order. -/
theorem analytic_correction_order_at_exit {n₁:ℕ} {X₁ ι₁:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype ι₁]
    {atlas:BufferedScalarAtlas ι₁ n₁ X₁} {c:ι₁→E n₁} {s:{r:ℝ // 0<r}}
    {blocks:ℕ→TransferBlock} {g:Reference.Draft.Metric n₁ X₁} {F:X₁→E (criticalDim n₁)}
    {μ L α low:ℝ} {stage:ℕ} {state:PhysicalIterationState (n:=n₁) (M:=X₁)}
    (data:PhysicalAnalyticState atlas c s blocks g F μ L α low stage state) :
    PhysicalCorrectionOrderAt atlas c s blocks g F μ L α low stage (blocks (stage+1)).grade state :=
  ⟨data,fun i z hz=>⟨(data.2.2 i z hz).2,(data.2.2 i z hz).1⟩⟩

/-- The quartic input pays the extra moment orders for the raw geometry actually read in
the MTJ source table. Its third feedback band has all the required room in derivative order. -/
theorem native_quartic_moment_orders (n r m:ℕ) :
    let L := nativeGridFeedbackDepth n r
    let N := quarticFeedbackBase m L (0:Fin 2).castSucc+3
    1≤N ∧ N+514≤quarticFeedbackOrder m L := by
  intro L N
  have depth := (nativeGridFeedbackDepth_spec n r).1
  have e := blockExponent_le r
  have small : physicalFeedbackMargin r≤(1:ℝ)/1024 := by
    unfold physicalFeedbackMargin
    linarith only [e]
  have room : 514≤L := by
    by_contra! h
    have lim : (((L+1:ℕ):ℝ))≤514 := by exact_mod_cast (show L+1≤514 by omega)
    have bound := mul_le_mul lim small (physicalFeedbackMargin_pos r).le (by norm_num : 0≤(514:ℝ))
    change 4<((L+1:ℕ):ℝ)*physicalFeedbackMargin r at depth
    linarith only [depth,bound]
  dsimp only [N,quarticFeedbackBase,quarticFeedbackOrder,Fin.val_castSucc,Fin.val_zero]
  omega

theorem normalized_native_shape_budget_of_low_or_width {n₁ : ℕ} {X₁ ι₁ : Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype ι₁]
    (atlas : BufferedScalarAtlas ι₁ n₁ X₁) (c : ι₁ → E n₁) (s : {r:ℝ // 0<r}) (small : (s:ℝ)≤1)
    (blocks : ℕ→TransferBlock) (g : Reference.Draft.Metric n₁ X₁) (F : X₁→E (criticalDim n₁))
    (μ L α low : ℝ) (stage : ℕ) (state : PhysicalIterationState (n:=n₁) (M:=X₁))
    (analytic : PhysicalAnalyticState atlas c s blocks g F μ L α low stage state)
    (m : ℕ) (grade : m+1 ≤ (blocks (stage+1)).grade) (v : {r:ℝ // 0<r})
    (unit : (v:ℝ) ≤ 1) (fit : m≤1 ∨ (v:ℝ) ≤ state.width*state.amplitude^(blocks stage).ε)
    (i : ι₁) (B : Set (E n₁)) (observed : B ⊆ atlas.observationSet c s i) :
    let w := state.width*state.amplitude^(blocks stage).ε
    let σ := (s:ℝ)*μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
    let pair := smoothedCorrectionPair (blocks stage).grade w native.part native.chart native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ
    let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : E n₁→X₁)) (c i) s
    let T := fderiv ℝ fn
    let P := max L 1
    (∀ x∈B,T x∈firstJets L α) ∧ WeightedJetBound m v B T P ∧
    (∀ k≤m,∀ x∈B,(v:ℝ)^k*(|μ⁻¹| * ‖iteratedFDeriv ℝ (k+2) fn x‖)≤|μ⁻¹| * P) :=
  normalized_native_shape_budget_at_source_order atlas c s small blocks g F μ L α low stage state
    _ (analytic_correction_order_at_exit analytic) m grade v unit fit i B observed


/-- On a scale bounded by the smoothed width the same estimate holds in any funded order. -/
theorem normalized_native_shape_budget {n₁ : ℕ} {X₁ ι₁ : Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype ι₁]
    (atlas : BufferedScalarAtlas ι₁ n₁ X₁) (c : ι₁ → E n₁) (s : {r:ℝ // 0<r}) (small : (s:ℝ)≤1)
    (blocks : ℕ→TransferBlock) (g : Reference.Draft.Metric n₁ X₁) (F : X₁→E (criticalDim n₁))
    (μ L α low : ℝ) (stage : ℕ) (state : PhysicalIterationState (n:=n₁) (M:=X₁))
    (analytic : PhysicalAnalyticState atlas c s blocks g F μ L α low stage state)
    (m : ℕ) (grade : m+1 ≤ (blocks (stage+1)).grade) (v : {r:ℝ // 0<r})
    (unit : (v:ℝ) ≤ 1) (fit : (v:ℝ) ≤ state.width*state.amplitude^(blocks stage).ε)
    (i : ι₁) (B : Set (E n₁)) (observed : B ⊆ atlas.observationSet c s i) :
    let w := state.width*state.amplitude^(blocks stage).ε
    let σ := (s:ℝ)*μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
    let pair := smoothedCorrectionPair (blocks stage).grade w native.part native.chart native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ
    let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : E n₁→X₁)) (c i) s
    let T := fderiv ℝ fn
    let P := max L 1
    (∀ x∈B,T x∈firstJets L α) ∧ WeightedJetBound m v B T P ∧
    (∀ k≤m,∀ x∈B,(v:ℝ)^k*(|μ⁻¹| * ‖iteratedFDeriv ℝ (k+2) fn x‖)≤|μ⁻¹| * P) :=
  normalized_native_shape_budget_of_low_or_width atlas c s small blocks g F μ L α low stage state
    analytic m grade v unit (Or.inr fit) i B observed

open GlobalEmbedding.NormalPolar in
theorem actualPolarOperator_eq_zero_of_gap
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K L : Submodule ℝ V) (gap : ¬ ‖K.starProjection-L.starProjection‖<1) :
    actualPolarOperator K.starProjection L.starProjection=0 := by
  classical
  let A := K.starProjection-L.starProjection
  let «D» := A^2
  let b (n : ℕ) := Ring.choose (-1/2 : ℝ) n • (-«D»)^n
  have nonsum : ¬Summable b := by
    intro hs
    have conv (n : ℕ) : ∑ kl ∈ Finset.antidiagonal n, b kl.1 * b kl.2 = «D»^n := by
      dsimp only [b]
      calc
        _ = (∑ kl ∈ Finset.antidiagonal n,
          Ring.choose (-1/2 : ℝ) kl.1 * Ring.choose (-1/2 : ℝ) kl.2) • (-«D»)^n := by
            rw [Finset.sum_smul]
            apply Finset.sum_congr rfl
            intro kl hkl
            rw [smul_mul_smul_comm, ←pow_add, Finset.mem_antidiagonal.mp hkl]
        _ = (-1 : ℝ)^n • (-«D»)^n := by rw [minus_half_choose_convolution]
        _ = «D»^n := by rw [←neg_one_smul ℝ «D», smul_pow, smul_smul, ←mul_pow]; norm_num
    have hg : Summable (fun n : ℕ => ‖«D»^n‖) := by
      simpa only [conv] using (summable_norm_sum_mul_antidiagonal_of_summable_norm hs.norm hs.norm)
    have ev : ∀ᶠ n : ℕ in Filter.atTop, ‖«D»^n‖ < 1 :=
      hg.tendsto_atTop_zero.eventually (Iio_mem_nhds zero_lt_one)
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ev
    have small := hN (2^N) (Nat.le_of_lt (Nat.lt_two_pow_self : N < 2^N))
    have ha : IsSelfAdjoint A := (isStarProjection_starProjection (U:=K)).isSelfAdjoint.sub
      (isStarProjection_starProjection (U:=L)).isSelfAdjoint
    have hD : IsSelfAdjoint «D» := ha.pow 2
    have dnorm : ‖«D»‖ = ‖A‖^2 := by simpa only [«D», pow_one] using ha.norm_pow_two_pow 1
    rw [hD.norm_pow_two_pow N, dnorm] at small
    exact (not_lt_of_ge (one_le_pow₀ (one_le_pow₀ (le_of_not_gt gap)))) small

  change actualInvSqrt «D» * K.starProjection * L.starProjection = 0
  rw [actualInvSqrt_eq_tsum,tsum_eq_zero_of_not_summable nonsum,zero_mul,zero_mul]

open GlobalEmbedding.NormalPolar in
private theorem norm_actualPolarOperator_le_one
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K L : Submodule ℝ V) :
    ‖actualPolarOperator K.starProjection L.starProjection‖ ≤ 1 := by
  classical
  let A := K.starProjection - L.starProjection
  let «D» := A ^ 2
  by_cases gap : ‖A‖ < 1
  · rw [← actualNormalPolarEquiv_operator K L gap]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖actualNormalPolarEquiv K L gap (L.orthogonalProjectionOnto x)‖ ≤ 1 * ‖x‖
    rw [LinearIsometryEquiv.norm_map, one_mul]
    exact L.norm_orthogonalProjectionOnto_apply_le x
  · rw [actualPolarOperator_eq_zero_of_gap K L gap,norm_zero]
    exact zero_le_one


open GlobalEmbedding.NormalPolar in
/-- A nondegenerate transported frame keeps its entire source norm.
The total polar series gives zero outside the projection-gap chart; that
branch can satisfy the injectivity premise only on a zero source. -/
theorem actualPolar_preserves_injective_columns
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (K L : Submodule ℝ V) (U : W→L[ℝ]V)
    (inside : ∀ w,U w∈L)
    (inject : Injective ((actualPolarOperator K.starProjection L.starProjection).comp U)) :
    ∀ w,actualPolarOperator K.starProjection L.starProjection (U w)∈K ∧
      ‖actualPolarOperator K.starProjection L.starProjection (U w)‖=‖U w‖ := by
  intro w
  by_cases gap : ‖K.starProjection-L.starProjection‖<1
  · let u : L := ⟨U w,inside w⟩
    rw [←actualNormalPolarEquiv_operator K L gap]
    change (actualNormalPolarEquiv K L gap (L.orthogonalProjectionOnto u):V)∈K ∧
      ‖(actualNormalPolarEquiv K L gap (L.orthogonalProjectionOnto u):V)‖=‖(u:V)‖
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact ⟨Subtype.property _,(actualNormalPolarEquiv K L gap).norm_map u⟩
  · have bad := actualPolarOperator_eq_zero_of_gap K L gap
    have vanish : w=0 := inject (by simp only [bad,ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.zero_apply])
    subst w
    exact ⟨by simpa only [map_zero] using K.zero_mem,by simp only [map_zero]⟩

open Installation.TerminalShapeBudget in
/-- At the held strength, the least gain in the complete physical frame
is at least the reciprocal strength. Both pulse and spare have gain one.
Parseval gives the bound without a loss depending on the number of slots. -/
theorem terminalHeldStrength_norm_floor {n₁ p₁ q₁ : ℕ}
    (frame : OldFrame n₁ p₁ q₁) (C : ℝ) (strength : 1≤C) (y : E n₁)
    (range : ∀ i:Fin q₁,frame.kind i=.ordinary → 0≤frame.cutoff i y ∧ frame.cutoff i y≤1) :
    ∀ v:E q₁,C⁻¹*‖v‖≤‖terminalHeldStrength frame C y v‖ := by
  classical
  let b := EuclideanSpace.basisFun (Fin q₁) ℝ
  let G := terminalHeldStrength frame C y
  have hc : 0<C := zero_lt_one.trans_le strength
  have hi : C⁻¹≤1 := by rw [inv_le_one₀ hc]; exact strength
  have gain (i:Fin q₁) : C⁻¹≤frame.gain C i y := by
    cases t : frame.kind i with
    | ordinary =>
      obtain ⟨_,one⟩ := range i t
      simp only [OldFrame.gain,t,div_eq_mul_inv]
      nlinarith [mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr hi)]
    | pulse => simpa only [OldFrame.gain,t] using hi
    | spare => simpa only [OldFrame.gain,t] using hi
  intro v
  have read : inner ℝ v (G v)=∑ i,frame.gain C i y*‖inner ℝ (b i) v‖^2 := by
    change inner ℝ v ((∑ i:Fin q₁,(innerSL ℝ (b i)).smulRight (frame.gain C i y • b i)) v)=_
    rw [_root_.sum_apply,inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ v (inner ℝ (b i) v • (frame.gain C i y • b i))=_
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm v (b i),Real.norm_eq_abs,sq_abs]
    ring
  have floor : C⁻¹*‖v‖^2 ≤ inner ℝ v (G v) := by
    rw [read,←b.sum_sq_norm_inner_right v,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (gain i) (sq_nonneg _)
  have bound := floor.trans (real_inner_le_norm v (G v))
  by_cases hv : v=0
  · simp [hv]
  · apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hv)).mp
    calc
      ‖v‖*(C⁻¹*‖v‖)=C⁻¹*‖v‖^2 := by ring
      _ ≤ ‖v‖*‖G v‖ := bound

open Installation.TerminalShapeBudget GlobalEmbedding.NormalPolar in
/-- In the terminal and the smoothed polar transport, the middle normal
is the target of the first map and the source of the second. Injectivity
of the final frame suffices for the exact norm identity on every held
vector and hence the same reciprocal-strength floor at the end. -/
theorem twice_polar_held_frame_floor {n₁ q₁ p₁ : ℕ}
    (frame : OldFrame n₁ p₁ q₁) (C : ℝ) (strength : 1≤C) (y : E n₁)
    (K₀ K₁ K₂ : Submodule ℝ (E p₁))
    (inside : ∀ v:E q₁,frame.frame y v∈K₀)
    (range : ∀ i:Fin q₁,frame.kind i=.ordinary → 0≤frame.cutoff i y ∧ frame.cutoff i y≤1) :
    let G := terminalHeldStrength frame C y
    let U := (frame.frame y).toContinuousLinearMap.comp G
    let P := actualPolarOperator K₁.starProjection K₀.starProjection
    let Q := actualPolarOperator K₂.starProjection K₁.starProjection
    let V := Q.comp (P.comp U)
    Injective V → ∀ v:E q₁, V v∈K₂ ∧ ‖V v‖=‖G v‖ ∧ C⁻¹*‖v‖≤‖V v‖ := by
  intro G U P Q V inject
  have inject₁ : Injective (P.comp U) := fun _ _ eq => inject (congrArg Q eq)
  have old := actualPolar_preserves_injective_columns K₁ K₀ U (fun w => inside (G w)) inject₁
  have post := actualPolar_preserves_injective_columns K₂ K₁ (P.comp U) (fun w => (old w).1) inject
  intro v
  have norm : ‖V v‖=‖G v‖ :=
    (post v).2.trans ((old v).2.trans ((frame.frame y).norm_map (G v)))
  refine ⟨(post v).1,norm,?_⟩
  rw [norm]
  exact terminalHeldStrength_norm_floor frame C strength y range v

open Endpoint Installation Installation.PolarGap Installation.FiniteInstallationFamily
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.PulseStageMetricBudget GlobalEmbedding.NormalPolar in
/-- At an actual funded observation the old isometry and both polar
operators in the measured frame are the operators of this very window.
Subtracting the native centering constant leaves the middle normal
unchanged. -/
theorem physical_terminal_frame_norm_floor {n₁ q₁ p₁ d₁ J : ℕ}
    {Reg La Do Co : Type*} [Fintype La] [Fintype Do] [Fintype Co]
    {K Ω : Set (E n₁)} {initial : MainPacket.Event La d₁→ℝ}
    {p : ShapePrices} {w : Window Reg La Do Co n₁ d₁ p₁}
    {frame : OldFrame n₁ p₁ q₁}
    (inputs : ShapeInputs J K Ω initial p w frame)
    (f₀ f₁ : E n₁→E p₁) (y : E n₁) (hy : y∈w.domain) (b : E p₁)
    (centered : f₀=ᶠ[𝓝 y] (fun z=>(w.old+w.Z) z-b)) :
    let G := terminalHeldStrength frame w.C y
    let V := (carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame) y).comp G
    Injective V → ∀ v:E q₁,‖V v‖=‖G v‖ ∧ w.C⁻¹*‖v‖≤‖V v‖ := by
  intro G V inject
  have mid : fderiv ℝ f₀ y=fderiv ℝ (w.old+w.Z) y := by
    exact centered.fderiv_eq.trans (fderiv_sub_const b)
  let K₀ := firstJetNormal (fderiv ℝ w.old y)
  let K₁ := firstJetNormal (fderiv ℝ (w.old+w.Z) y)
  let K₂ := firstJetNormal (fderiv ℝ f₁ y)
  have inside (v:E q₁) : frame.frame y v∈K₀ := by
    rw [show K₀=LinearMap.range (frame.frame y).toLinearMap from (inputs.frameImage y hy).symm]
    exact ⟨v,rfl⟩
  have same : V=
      (actualPolarOperator K₂.starProjection K₁.starProjection).comp
        ((actualPolarOperator K₁.starProjection K₀.starProjection).comp
          ((frame.frame y).toContinuousLinearMap.comp G)) := by
    ext v
    simp only [V,carrierTransportedFrame,terminalCarrierFrame,ContinuousLinearMap.comp_apply,mid,K₀,K₁,K₂]
  have funded := twice_polar_held_frame_floor frame w.C inputs.valid.C_ge y K₀ K₁ K₂ inside
    (fun i kind => inputs.cutoff_range i y hy kind) (same ▸ inject)
  intro v
  simpa only [same] using (funded v).2


open Installation.TerminalShapeBudget in
/-- The actual diagonal gains form a contraction in the orthonormal
held basis, also at the two ends of each physical cutoff. -/
theorem terminalHeldStrength_contraction {n₁ p₁ q₁ : ℕ}
    (frame : OldFrame n₁ p₁ q₁) (C : ℝ) (strength : 1≤C) (y : E n₁)
    (range : ∀ i:Fin q₁,frame.kind i=.ordinary → 0≤frame.cutoff i y ∧ frame.cutoff i y≤1) :
    ∀ v:E q₁,‖terminalHeldStrength frame C y v‖≤‖v‖ := by
  classical
  let b := EuclideanSpace.basisFun (Fin q₁) ℝ
  let G := terminalHeldStrength frame C y
  have hc : 0<C := zero_lt_one.trans_le strength
  have hi : C⁻¹≤1 := (inv_le_one₀ hc).mpr strength
  have gain (i:Fin q₁) : ‖frame.gain C i y‖≤1 := by
    cases t : frame.kind i with
    | ordinary =>
      obtain ⟨hz,ho⟩ := range i t
      rw [Real.norm_eq_abs,abs_le]
      simp only [OldFrame.gain,t,div_eq_mul_inv]
      have pos := mul_nonneg hz (inv_nonneg.mpr hc.le)
      have up := mul_le_mul_of_nonneg_left hi hz
      constructor <;> linarith
    | pulse => simp [OldFrame.gain,t]
    | spare => simp [OldFrame.gain,t]
  intro v
  have coord (i:Fin q₁) : inner ℝ (b i) (G v)=inner ℝ (b i) v * frame.gain C i y := by
    change inner ℝ (b i) ((∑ j:Fin q₁,(innerSL ℝ (b j)).smulRight (frame.gain C j y • b j)) v)=_
    rw [_root_.sum_apply,inner_sum,Finset.sum_eq_single i]
    · change inner ℝ (b i) (inner ℝ (b i) v • (frame.gain C i y • b i))=_
      rw [real_inner_smul_right,real_inner_smul_right,b.inner_eq_ite,if_pos rfl,mul_one]
    · intro j _ ne
      change inner ℝ (b i) (inner ℝ (b j) v • (frame.gain C j y • b j))=0
      rw [real_inner_smul_right,real_inner_smul_right,b.inner_eq_ite,if_neg (Ne.symm ne),mul_zero,mul_zero]
    · simp
  have sq : ‖G v‖^2≤‖v‖^2 := calc
    _ = ∑ i,‖inner ℝ (b i) (G v)‖^2 := (b.sum_sq_norm_inner_right _).symm
    _ ≤ ∑ i,‖inner ℝ (b i) v‖^2 := Finset.sum_le_sum fun i _ => by
      rw [coord,norm_mul]
      apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ 2
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (gain i) (norm_nonneg (inner ℝ (b i) v))
    _ = _ := b.sum_sq_norm_inner_right _
  change ‖G v‖≤‖v‖
  nlinarith [norm_nonneg v,norm_nonneg (G v)]

open Endpoint Installation Installation.PolarGap Installation.FiniteInstallationFamily
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.PulseStageMetricBudget GlobalEmbedding.NormalPolar in
/-- Read the normal space, gain range and centered derivative from the
same funded initial window. The later map is arbitrary. When its actual
frame is injective both polar maps preserve the complete gained norm. -/
theorem terminal_frame_from_funded_normals {n₁ q₁ p₁ d₁ : ℕ}
    {Reg La Do Co : Type*} [Fintype La] [Fintype Do] [Fintype Co]
    (w : Window Reg La Do Co n₁ d₁ p₁) (frame : OldFrame n₁ p₁ q₁)
    (f₀ f₁ : E n₁→E p₁) (y : E n₁) (hC : 1≤w.C)
    (image : LinearMap.range (frame.frame y).toLinearMap=firstJetNormal (fderiv ℝ w.old y))
    (cut : ∀ i:Fin q₁,frame.kind i=.ordinary → 0≤frame.cutoff i y ∧ frame.cutoff i y≤1)
    (middle : fderiv ℝ f₀ y=fderiv ℝ (w.old+w.Z) y) :
    let G := terminalHeldStrength frame w.C y
    let V := (carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame) y).comp G
    Injective V → ‖V‖≤1 ∧ ∀ v:E q₁,w.C⁻¹*‖v‖≤‖V v‖ ∧ ‖V v‖=‖G v‖ := by
  intro G V inject
  let K₀ := firstJetNormal (fderiv ℝ w.old y)
  let K₁ := firstJetNormal (fderiv ℝ (w.old+w.Z) y)
  let K₂ := firstJetNormal (fderiv ℝ f₁ y)
  have inside (v:E q₁) : frame.frame y v∈K₀ := by
    rw [show K₀=LinearMap.range (frame.frame y).toLinearMap from image.symm]
    exact ⟨v,rfl⟩
  have same : V=
      (actualPolarOperator K₂.starProjection K₁.starProjection).comp
        ((actualPolarOperator K₁.starProjection K₀.starProjection).comp
          ((frame.frame y).toContinuousLinearMap.comp G)) := by
    ext v
    simp only [V,carrierTransportedFrame,terminalCarrierFrame,ContinuousLinearMap.comp_apply,middle,K₀,K₁,K₂]
  have bound := twice_polar_held_frame_floor frame w.C hC y K₀ K₁ K₂ inside cut (same ▸ inject)
  have all (v:E q₁) : w.C⁻¹*‖v‖≤‖V v‖ ∧ ‖V v‖=‖G v‖ := by
    rw [same]
    exact ⟨(bound v).2.2,(bound v).2.1⟩
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_),all⟩
  rw [(all v).2,one_mul]
  exact terminalHeldStrength_contraction frame w.C hC y cut v

/-- The admissible complete frames form a closed part of a finite
operator ball. Its lower bound survives limits throughout the compact
family, including limits along a change of material chart. -/
theorem compact_held_normal_frames {q₁ p₁ : ℕ} (C B : ℝ) :
    IsCompact {L:E q₁→L[ℝ]E p₁ | ‖L‖≤B ∧ ∀ v:E q₁,C⁻¹*‖v‖≤‖L v‖} := by
  let H : Set (E q₁→L[ℝ]E p₁) := ⋂ v:E q₁,{L | C⁻¹*‖v‖≤‖L v‖}
  have closed : IsClosed H := isClosed_iInter fun v =>
    isClosed_le continuous_const ((ContinuousLinearMap.apply ℝ (E p₁) v).continuous.norm)
  have eq : {L:E q₁→L[ℝ]E p₁ | ‖L‖≤B ∧ ∀ v:E q₁,C⁻¹*‖v‖≤‖L v‖}=
      Metric.closedBall 0 B∩H := by
    ext L
    simp only [Metric.mem_closedBall,dist_zero_right,H,mem_inter_iff,mem_iInter,mem_setOf_eq]
  rw [eq]
  exact (isCompact_closedBall _ _).inter_right closed

/-- Transporting an already bounded family of named columns through the
actual polar operator preserves each column bound. The full operator
has the sum of these finite coordinate bounds. -/
theorem transported_frozen_columns {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {q₁ : ℕ} (K L : Submodule ℝ V) (U : E q₁→L[ℝ] V)
    (c : Fin q₁→ℝ) (cols : ∀ i,‖U (EuclideanSpace.single i (1:ℝ))‖≤c i) :
    let out := (actualPolarOperator K.starProjection L.starProjection).comp U
    (∀ i,‖out (EuclideanSpace.single i (1:ℝ))‖≤c i) ∧ ‖out‖≤∑ i,c i := by
  intro out
  have each (i : Fin q₁) : ‖out (EuclideanSpace.single i (1:ℝ))‖≤c i := by
    let z := U (EuclideanSpace.single i (1:ℝ))
    calc
      _ ≤ ‖actualPolarOperator K.starProjection L.starProjection‖*‖z‖ :=
        (actualPolarOperator K.starProjection L.starProjection).le_opNorm z
      _ ≤ 1*‖z‖ := mul_le_mul_of_nonneg_right (norm_actualPolarOperator_le_one K L) (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using cols i
  refine ⟨each,?_⟩
  apply out.opNorm_le_bound (Finset.sum_nonneg (fun i _ => (norm_nonneg _).trans (cols i)))
  intro w
  let b₁ := EuclideanSpace.basisFun (Fin q₁) ℝ
  have eq := congrArg out (b₁.sum_repr w)
  simp only [map_sum,map_smul] at eq
  calc
    ‖out w‖ = ‖∑ i,b₁.repr w i • out (b₁ i)‖ := congrArg norm eq.symm
    _ ≤ ∑ i,‖b₁.repr w i • out (b₁ i)‖ := norm_sum_le _ _
    _ ≤ ∑ i,c i*‖w‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,mul_comm]
      exact mul_le_mul (by simpa only [b₁,EuclideanSpace.basisFun_apply] using each i)
        (by simpa only [b₁,EuclideanSpace.basisFun_repr] using PiLp.norm_apply_le w i)
        (norm_nonneg _) ((norm_nonneg _).trans (cols i))
    _ = _ := (Finset.sum_mul ..).symm

/-- On an adjustable material ball, the purchased coarse row price sets an explicit
upper bound on the new radius. Positive jets and the oscillation then cost at most
the chosen tolerance, and the zeroth jet uses the measured center value. -/
theorem normal_row_price_on_refined_ball {X S T:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (row:X→S→L[ℝ]T) (y:X) (J:ℕ)
    (w:{r:ℝ // 0<r}) (d:ℝ) (hd:0<d) (C:ℝ)
    (coarse:WeightedJetBound (max 1 J) w (Metric.closedBall y d) row C)
    (diff:∀ z∈Metric.closedBall y d,DifferentiableAt ℝ row z)
    (A η:ℝ) (center:‖row y‖≤A) (positive:0<η) :
    let radius := min d (min (w:ℝ) (η*(w:ℝ)/(1+C)))
    0<radius ∧ ∀ v:{r:ℝ // 0<r},(v:ℝ)≤radius →
      (∀ z∈Metric.closedBall y (v:ℝ),‖row z-row y‖≤η) ∧
      WeightedJetBound J v (Metric.closedBall y (v:ℝ)) row (A+η) := by
  intro radius
  have hC:=coarse.1
  have denom : 0<1+C := by linarith
  have hA : 0≤A := (norm_nonneg _).trans center
  refine ⟨lt_min hd (lt_min w.property (div_pos (mul_pos positive w.property) denom)),?_⟩
  intro v hv
  have vd : (v:ℝ)≤d := hv.trans (min_le_left _ _)
  have vrest := hv.trans (min_le_right d _)
  have vw : (v:ℝ)≤(w:ℝ) := vrest.trans (min_le_left _ _)
  have paid : (v:ℝ)*(1+C)≤η*(w:ℝ) :=
    (le_div_iff₀ denom).mp (vrest.trans (min_le_right _ _))
  have fee : (v:ℝ)*C≤η*(w:ℝ) := by nlinarith only [paid,v.property.le]
  have ratio : (v:ℝ)/(w:ℝ)≤1 := (div_le_iff₀ w.property).mpr (by simpa only [one_mul] using vw)
  have scaled : ((v:ℝ)/(w:ℝ))*C≤η := by
    calc
      _ = ((v:ℝ)*C)/(w:ℝ) := by ring
      _ ≤ η := (div_le_iff₀ w.property).mpr fee
  have sub : Metric.closedBall y (v:ℝ)⊆Metric.closedBall y d := Metric.closedBall_subset_closedBall vd
  have gradient (z:X) (hz:z∈Metric.closedBall y (v:ℝ)) : ‖fderiv ℝ row z‖≤C/(w:ℝ) := by
    apply (le_div_iff₀ w.property).2
    simpa only [pow_one,norm_iteratedFDeriv_one,mul_comm _ (w:ℝ)] using
      coarse.2 1 (le_max_left _ _) z (sub hz)
  have oscillation (z:X) (hz:z∈Metric.closedBall y (v:ℝ)) : ‖row z-row y‖≤η := by
    have bound := (convex_closedBall y (v:ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun t ht => diff t (sub ht)) gradient (Metric.mem_closedBall_self v.property.le) hz
    have distance : ‖z-y‖≤(v:ℝ) := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
    calc
      _ ≤ C/(w:ℝ)*‖z-y‖ := bound
      _ ≤ C/(w:ℝ)*(v:ℝ) := mul_le_mul_of_nonneg_left distance (div_nonneg hC w.property.le)
      _ = ((v:ℝ)/(w:ℝ))*C := by ring
      _ ≤ η := scaled
  refine ⟨oscillation,add_nonneg hA positive.le,?_⟩
  intro k hk z hz
  cases k with
  | zero =>
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
    calc
      _ = ‖(row z-row y)+row y‖ := by rw [sub_add_cancel]
      _ ≤ ‖row z-row y‖+‖row y‖ := norm_add_le _ _
      _ ≤ A+η := by linarith only [oscillation z hz,center]
  | succ l =>
    have nonneg : 0≤(v:ℝ)/(w:ℝ) := div_nonneg v.property.le w.property.le
    have loss : ((v:ℝ)/(w:ℝ))^(l+1)≤(v:ℝ)/(w:ℝ) := by
      simpa only [pow_one] using
        (pow_le_pow_of_le_one nonneg ratio (Nat.succ_le_succ (Nat.zero_le l)))
    have price := coarse.2 (l+1) (hk.trans (le_max_right _ _)) z (sub hz)
    calc
      (v:ℝ)^(l+1)*‖iteratedFDeriv ℝ (l+1) row z‖ =
        ((v:ℝ)/(w:ℝ))^(l+1)*((w:ℝ)^(l+1)*‖iteratedFDeriv ℝ (l+1) row z‖) := by
          rw [←mul_assoc,←mul_pow,show (v:ℝ)/(w:ℝ)*(w:ℝ)=(v:ℝ) by field_simp [w.property.ne']]
      _ ≤ ((v:ℝ)/(w:ℝ))^(l+1)*C := mul_le_mul_of_nonneg_left price (pow_nonneg nonneg _)
      _ ≤ ((v:ℝ)/(w:ℝ))*C := mul_le_mul_of_nonneg_right loss hC
      _ ≤ η := scaled
      _ ≤ A+η := le_add_of_nonneg_left hA

/-- The comparison radius stays fixed when measuring on a smaller scale.
Taking one spatial derivative costs its reciprocal; order k also gains
the kth power of the ratio of the two scales. -/
theorem native_next_spatial_jet {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f₁:X→Y) {S:Set X}
    (w v:{r:ℝ // 0<r}) (J:ℕ) (R:ℝ) (price:WeightedJetBound (J+1) w S f₁ R) :
    (∀ k≤J,∀ x∈S,(v:ℝ)^k*‖iteratedFDeriv ℝ k (fderiv ℝ f₁) x‖≤
      ((v:ℝ)/(w:ℝ))^k*(R/(w:ℝ))) ∧
    ((v:ℝ)≤w → WeightedJetBound J v S f₁ R ∧
      WeightedJetBound J v S (fderiv ℝ f₁) (R/(w:ℝ))) := by
  have next (k:ℕ) (hk:k≤J) (x:X) (hx:x∈S) :
      (v:ℝ)^k*‖iteratedFDeriv ℝ k (fderiv ℝ f₁) x‖≤
        ((v:ℝ)/(w:ℝ))^k*(R/(w:ℝ)) := by
    have paid := price.2 (k+1) (Nat.add_le_add_right hk 1) x hx
    calc
      _ = ((v:ℝ)/(w:ℝ))^k*
          (((w:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) f₁ x‖)/(w:ℝ)) := by
            rw [norm_iteratedFDeriv_fderiv,div_pow,pow_succ]
            field_simp [w.property.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right paid w.property.le)
        (pow_nonneg (div_nonneg v.property.le w.property.le) _)
  refine ⟨next,?_⟩
  intro small
  have bounded : (v:ℝ)/(w:ℝ)≤1 := (div_le_one w.property).mpr small
  refine ⟨⟨price.1,?_⟩,⟨div_nonneg price.1 w.property.le,?_⟩⟩
  · intro k hk x hx
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le small k) (norm_nonneg _)).trans
      (price.2 k (hk.trans (Nat.le_succ _)) x hx)
  · intro k hk x hx
    exact (next k hk x hx).trans ((mul_le_mul_of_nonneg_right
      (pow_le_one₀ (div_nonneg v.property.le w.property.le) bounded)
      (div_nonneg price.1 w.property.le)).trans_eq (one_mul _))


/-- The value of the derivative row uses the original first reading at y.
Its variation and positive weighted orders can then be made small on the
same material subball. Only the subball radius depends on the loss R/w. -/
theorem native_derivative_row_on_subball {X S T:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (row:X→S→L[ℝ]T)
    (y:X) (J:ℕ) (w:{r:ℝ // 0<r}) (d:ℝ) (hd:0<d) (R:ℝ)
    (coarse:WeightedJetBound (max 1 J+1) w (Metric.closedBall y d) row R)
    (diff:∀ x∈Metric.closedBall y d,DifferentiableAt ℝ (fderiv ℝ row) x)
    (A η:ℝ) (center:‖fderiv ℝ row y‖≤A) (pos:0<η) :
    let cost := R/(w:ℝ)
    let δloc := min d (min (w:ℝ) (η*(w:ℝ)/(1+cost)))
    0<δloc ∧ ∀ v:{r:ℝ // 0<r},(v:ℝ)≤δloc →
      (∀ x∈Metric.closedBall y (v:ℝ),‖fderiv ℝ row x-fderiv ℝ row y‖≤η) ∧
      WeightedJetBound J v (Metric.closedBall y (v:ℝ)) (fderiv ℝ row) (A+η) := by
  intro cost δloc
  have paid := (native_next_spatial_jet row w w (max 1 J) R coarse).2 le_rfl
  exact normal_row_price_on_refined_ball (fderiv ℝ row) y J w d hd cost paid.2
    diff A η center pos


/-- In the actual native chart one more order in the position table
controls the derivative of its normalized curvature. The bigger radius
w stays below the original state.width times state.amplitude^ε. -/
theorem normalized_native_shape_next_order {n₁:ℕ} {X₁ ι₁:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype ι₁]
    (atlas:BufferedScalarAtlas ι₁ n₁ X₁) (c:ι₁→E n₁) (s:{r:ℝ // 0<r}) (small:(s:ℝ)≤1)
    (blocks:ℕ→TransferBlock) (g:Reference.Draft.Metric n₁ X₁) (F:X₁→E (criticalDim n₁))
    (μ L α low:ℝ) (stage:ℕ) (state:PhysicalIterationState (n:=n₁) (M:=X₁))
    (analytic:PhysicalAnalyticState atlas c s blocks g F μ L α low stage state)
    (J:ℕ) (grade:J+2≤(blocks (stage+1)).grade) (w:{r:ℝ // 0<r})
    (unit:(w:ℝ)≤1) (fit:(w:ℝ)≤state.width*state.amplitude^(blocks stage).ε)
    (i:ι₁) (S:Set (E n₁)) (observed:S⊆atlas.observationSet c s i) :
    let β := state.width*state.amplitude^(blocks stage).ε
    let σ := (s:ℝ)*μ
    let current := installedPosition F state.position σ
    let T₀ := originalTransferDemand g current σ state.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
    let pair := smoothedCorrectionPair (blocks stage).grade β native.part native.chart native.cutoff
      state.position T₀
    let Fbar := installedPosition F pair.1 σ
    let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : E n₁→X₁)) (c i) s
    let P := max L 1
    (∀ x∈S,fderiv ℝ fn x∈firstJets L α) ∧
    WeightedJetBound (J+1) w S (fderiv ℝ fn) P ∧
    (∀ k≤J+1,∀ x∈S,(w:ℝ)^k*(|μ⁻¹| * ‖iteratedFDeriv ℝ (k+2) fn x‖)≤|μ⁻¹| * P) ∧
    ∀ v:{r:ℝ // 0<r},∀ k≤J,∀ x∈S,
      (v:ℝ)^k*(|μ⁻¹| * ‖iteratedFDeriv ℝ (k+3) fn x‖)≤
        ((v:ℝ)/(w:ℝ))^k*((|μ⁻¹| * P)/(w:ℝ)) := by
  intro β σ current T₀ native pair Fbar fn P
  obtain ⟨first,slopes,curvature⟩ := normalized_native_shape_budget atlas c s small blocks g F μ L α
    low stage state analytic (J+1) grade w unit fit i S observed
  refine ⟨first,slopes,curvature,?_⟩
  intro v k hk x hx
  have price := curvature (k+1) (Nat.add_le_add_right hk 1) x hx
  change (w:ℝ)^(k+1)*(|μ⁻¹| * ‖iteratedFDeriv ℝ (k+3) fn x‖)≤|μ⁻¹| * P at price
  calc
    _ = ((v:ℝ)/(w:ℝ))^k*
        (((w:ℝ)^(k+1)*(|μ⁻¹| * ‖iteratedFDeriv ℝ (k+3) fn x‖))/(w:ℝ)) := by
          rw [div_pow,pow_succ]
          field_simp [w.property.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right price w.property.le)
      (pow_nonneg (div_nonneg v.property.le w.property.le) _)


/-- On the original analytic state the second derivative of the first array
already has an unweighted price. For positive differentiated orders the square
of the native smoothing width absorbs the single reciprocal width from
differentiating the curvature. This bound holds on the whole observation set. -/
theorem normalized_native_curvature_on_squared_scale {n₁:ℕ} {X₁ ι₁:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype ι₁]
    (atlas:BufferedScalarAtlas ι₁ n₁ X₁) (c:ι₁→E n₁) (s:{r:ℝ // 0<r}) (small:(s:ℝ)≤1)
    (blocks:ℕ→TransferBlock) (g:Reference.Draft.Metric n₁ X₁) (F:X₁→E (criticalDim n₁))
    (μ L α low:ℝ) (stage:ℕ) (state:PhysicalIterationState (n:=n₁) (M:=X₁))
    (analytic:PhysicalAnalyticState atlas c s blocks g F μ L α low stage state)
    (J:ℕ) (grade:J+2≤(blocks (stage+1)).grade)
    (i:ι₁) (S:Set (E n₁)) (observed:S⊆atlas.observationSet c s i) :
    let β := state.width*state.amplitude^(blocks stage).ε
    let σ := (s:ℝ)*μ
    let current := installedPosition F state.position σ
    let T₀ := originalTransferDemand g current σ state.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
    let pair := smoothedCorrectionPair (blocks stage).grade β native.part native.chart native.cutoff
      state.position T₀
    let Fbar := installedPosition F pair.1 σ
    let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : E n₁→X₁)) (c i) s
    let P := max L 1
    let w := min 1 β
    (∀ x∈S,fderiv ℝ fn x∈firstJets L α) ∧
    ∀ v:{r:ℝ // 0<r},(v:ℝ)≤w^2 →
      WeightedJetBound (J+1) v S (fderiv ℝ fn) P ∧
      (∀ k≤J+1,∀ x∈S,(v:ℝ)^k*(|μ⁻¹| * ‖iteratedFDeriv ℝ (k+2) fn x‖)≤|μ⁻¹| * P) ∧
      ∀ k≤J,∀ x∈S,(v:ℝ)^k*(|μ⁻¹| * ‖iteratedFDeriv ℝ (k+3) fn x‖)≤|μ⁻¹| * P := by
  intro β σ current T₀ native pair Fbar fn P w
  have βpos : 0<β := by
    dsimp only [β]
    have amp := state.positive
    have base := state.width_pos
    positivity
  let s₁ : {r:ℝ // 0<r} := ⟨w,lt_min zero_lt_one βpos⟩
  have unit : (s₁:ℝ)≤1 := min_le_left _ _
  have fit : (s₁:ℝ)≤β := min_le_right _ _
  obtain ⟨first,_,_,third⟩ := normalized_native_shape_next_order atlas c s small blocks g F μ L α low
    stage state analytic J grade s₁ unit fit i S observed
  refine ⟨first,?_⟩
  intro v vsq
  have wpos : 0<w := s₁.property
  have wone : w≤1 := unit
  have vw : (v:ℝ)≤w := vsq.trans (by simpa only [pow_two,one_mul] using
    (mul_le_mul_of_nonneg_right wone wpos.le))
  obtain ⟨_,firstRow,second⟩ := normalized_native_shape_budget atlas c s small blocks g F μ L α low
    stage state analytic (J+1) grade v (vw.trans unit) (vw.trans fit) i S observed
  refine ⟨firstRow,second,?_⟩
  intro k hk x hx
  cases k with
  | zero =>
    have atX := (analytic.native_tables small).2.2 i x (observed hx)
    have lowJet : ‖iteratedFDeriv ℝ 2 (fderiv ℝ fn) x‖≤L := atX.2.1 2 le_rfl
    have third₀ : ‖iteratedFDeriv ℝ 3 fn x‖≤P :=
      (show ‖iteratedFDeriv ℝ 3 fn x‖≤L by
        simpa only [norm_iteratedFDeriv_fderiv] using lowJet).trans (le_max_left _ _)
    simpa only [pow_zero,one_mul] using mul_le_mul_of_nonneg_left third₀ (abs_nonneg μ⁻¹)
  | succ l =>
    have ratio : (v:ℝ)/w≤w := (div_le_iff₀ wpos).mpr (by simpa only [pow_two] using vsq)
    have nonneg : 0≤(v:ℝ)/w := div_nonneg v.property.le wpos.le
    have power : ((v:ℝ)/w)^(l+1)≤w :=
      (show ((v:ℝ)/w)^(l+1)≤(v:ℝ)/w by
        simpa only [pow_one] using
          pow_le_pow_of_le_one nonneg (ratio.trans wone) (Nat.succ_le_succ (Nat.zero_le l))).trans ratio
    have Hpos : 0≤|μ⁻¹| * P := mul_nonneg (abs_nonneg _) (zero_le_one.trans (le_max_right _ _))
    calc
      _ ≤ ((v:ℝ)/w)^(l+1)*((|μ⁻¹| * P)/w) := third v (l+1) hk x hx
      _ ≤ w*((|μ⁻¹| * P)/w) := mul_le_mul_of_nonneg_right power (div_nonneg Hpos wpos.le)
      _ = _ := by field_simp [wpos.ne'] <;> ring

/-- A terminal length may be prescribed before this test is applied.
The size inequality displays the reciprocal smoothing width of the first
derivative. The admissible material ball is kept as a separate condition. -/
theorem spatial_row_pair_at_prescribed_scale {X S T:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (row:X→S→L[ℝ]T)
    (J:ℕ) (w t:{r:ℝ // 0<r}) (unit:(w:ℝ)≤1) (y:X) (d:ℝ) (hd:0<d) (R:ℝ)
    (coarse:WeightedJetBound (max 1 J+1) w (Metric.closedBall y d) row R)
    (smooth₀:∀ x∈Metric.closedBall y d,DifferentiableAt ℝ row x)
    (smooth₁:∀ x∈Metric.closedBall y d,DifferentiableAt ℝ (fderiv ℝ row) x)
    (B η:ℝ) (value:‖row y‖≤B) (first:‖fderiv ℝ row y‖≤B) (pos:0<η)
    (inside:(t:ℝ)≤d) (smaller:(t:ℝ)≤w) (fee:(t:ℝ)*(1+R/(w:ℝ))≤η*(w:ℝ)) :
    (∀ x∈Metric.closedBall y (t:ℝ),‖row x-row y‖≤η ∧ ‖fderiv ℝ row x-fderiv ℝ row y‖≤η) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) row (B+η) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) (fderiv ℝ row) (B+η) := by
  have hR := coarse.1
  have step : R≤R/(w:ℝ) := (le_div_iff₀ w.property).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left unit hR)
  have valueFee : (t:ℝ)*(1+R)≤η*(w:ℝ) :=
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) step) t.property.le).trans fee
  have room₀ : (t:ℝ)≤min d (min (w:ℝ) (η*(w:ℝ)/(1+R))) :=
    le_min inside (le_min smaller ((le_div_iff₀ (by linarith : 0<1+R)).mpr valueFee))
  have loss : 0≤R/(w:ℝ) := div_nonneg hR w.property.le
  have room₁ : (t:ℝ)≤min d (min (w:ℝ) (η*(w:ℝ)/(1+R/(w:ℝ)))) :=
    le_min inside (le_min smaller ((le_div_iff₀ (by linarith : 0<1+R/(w:ℝ))).mpr fee))
  have low : WeightedJetBound (max 1 J) w (Metric.closedBall y d) row R :=
    ⟨hR,fun k hk x hx=>coarse.2 k (hk.trans (Nat.le_succ _)) x hx⟩
  obtain ⟨osc₀,val⟩ := (normal_row_price_on_refined_ball row y J w d hd R low smooth₀ B η value pos).2 t room₀
  obtain ⟨osc₁,jet⟩ :=
    (native_derivative_row_on_subball row y J w d hd R coarse smooth₁ B η first pos).2 t room₁
  exact ⟨fun x hx=>⟨osc₀ x hx,osc₁ x hx⟩,val,jet⟩

/-- This form can be checked directly with a state-width power estimate,
without dividing the prescribed terminal length by the smoothing width. -/
theorem spatial_squared_width_fee {t w η R:ℝ} (positive:0<w) (unit:w≤1) (ht:0≤t)
    (paid:t*(1+R)≤η*w^2) : t*(1+R/w)≤η*w := by
  apply (mul_le_mul_iff_of_pos_right positive).mp
  calc
    t*(1+R/w)*w = t*(w+R) := by field_simp [positive.ne'] <;> ring
    _ ≤ t*(1+R) := mul_le_mul_of_nonneg_left (add_le_add unit (le_refl R)) ht
    _ ≤ η*w^2 := paid
    _ = η*w*w := by ring

/-- Both original feedback bands at their prescribed wavelength. The auxiliary
moment radius is strictly larger than that wavelength. The 512th power of
its ratio to the native width pays one reciprocal native width. -/
theorem native_feedback_interpolation_window {n₁:ℕ} {X₁ ι₁:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype ι₁]
    {A:BufferedScalarAtlas ι₁ n₁ X₁} {c:ι₁→E n₁} {s:{r:ℝ // 0<r}} {small:(s:ℝ)≤1}
    {blocks:ℕ→TransferBlock} {g:Reference.Draft.Metric n₁ X₁} {F:X₁→E (criticalDim n₁)}
    {μ:ℝ} {stage:ℕ} {p:PhysicalIterationState (n:=n₁) (M:=X₁)}
    (standard:PhysicalIterationStandard A c s small blocks g F ((s:ℝ)*μ) stage p)
    (exp:(blocks stage).ε=blockExponent stage/2048) (par:PhysicalFeedbackParameters n₁ stage)
    (x:ℝ) (label:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) :
    let h := p.amplitude
    let w := p.width*h^(blocks stage).ε
    let a := blockExponent stage/1024
    let u := w*h^a
    let t := Real.sqrt (h^x)
    let gain := physicalFeedbackMargin stage-a
    0<w ∧ w≤1 ∧ 0<u ∧ u≤w ∧ 0<t ∧ t≤u ∧ 0<gain ∧ t/u≤h^gain ∧
      (∀ k:ℕ,(u/w)^(512+k)≤w) ∧ ∀ M₁:ℝ,0≤M₁ → ∀ η:ℝ,0<η →
        h≤fixedSourceThreshold M₁ gain η → M₁*(t/u)≤η := by
  intro h w a u t gain
  have hh : 0<h := p.positive
  have h1 : h≤1 := p.small.le
  have aa := blockExponent_pos stage
  have gap := standard.feedback_margin exp
  have hg : 0<gain := by
    dsimp only [gain,a,physicalFeedbackMargin]
    linarith only [aa]
  have width : w=h^(p.incomingExponent+(blocks stage).ε) := (Real.rpow_add hh _ _).symm
  have hw : 0<w := by rw [width]; exact Real.rpow_pos_of_pos hh _
  have hw1 : w≤1 := by
    rw [width]
    exact Real.rpow_le_one hh.le h1 (add_nonneg p.nonnegativeExponent (blocks stage).ε_pos.le)
  have ha : 0<a := div_pos aa (by norm_num)
  have unit := Real.rpow_le_one hh.le h1 ha.le
  have hu : 0<u := mul_pos hw (Real.rpow_pos_of_pos hh _)
  have uw : u≤w := mul_le_of_le_one_right hw.le unit
  have frac : u/w=h^a := by dsimp only [u]; field_simp [hw.ne']
  have ht : 0<t := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have root : t=h^(x/2) := by
    rw [show t=Real.sqrt (h^x) from rfl,Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    congr 1
    ring
  have rangeX : blockExponent stage≤x := by rcases label with e | e <;> rw [e] <;> linarith [par.beta_pos]
  have scale : u=h^(p.incomingExponent+(blocks stage).ε+a) := by
    exact (congrArg (fun z:ℝ=>z*h^a) width).trans (Real.rpow_add hh _ _).symm
  have fine : t/u≤h^gain := by
    rw [root,scale,←Real.rpow_sub hh]
    apply Real.rpow_le_rpow_of_exponent_ge hh h1
    dsimp only [gain]
    linarith only [gap,rangeX]
  have tu : t≤u := (div_le_one hu).mp (fine.trans (Real.rpow_le_one hh.le h1 hg.le))
  have power : (u/w)^512≤w := by
    rw [frac,width]
    calc
      (h^a)^(512:ℕ) = (h^a)^((512:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ = h^(a*(512:ℝ)) := (Real.rpow_mul hh.le _ _).symm
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_ge hh h1
        dsimp only [a]
        linarith only [gap,physicalFeedbackMargin_pos stage]
  refine ⟨hw,hw1,hu,uw,ht,tu,hg,fine,?_,?_⟩
  · intro k
    have rat : 0≤u/w := div_nonneg hu.le hw.le
    have rat₁ : u/w≤1 := (div_le_one hw).mpr uw
    exact (pow_le_pow_of_le_one rat rat₁ (Nat.le_add_right 512 k)).trans power
  · intro M₁ hM η hη paid
    obtain ⟨_,_,allowed⟩ := fixedSourceThreshold_spec hM hg hη
    have bound := allowed h 1 hh paid zero_lt_one le_rfl 1 le_rfl M₁ hM le_rfl
    exact (mul_le_mul_of_nonneg_left fine hM).trans
      (by simpa only [one_mul,pow_one,mul_comm M₁] using bound)

open MeasureTheory in
/-- A moment kernel recovers the intermediate derivatives on the actual inner
observation set from the bounded field and the paid top derivatives on its
collar. The convolution is used only inside this estimate. -/
theorem native_intermediate_material_jets {n₁:ℕ} {Y:Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] (m J:ℕ) (u:E n₁→Y) (U V:Set (E n₁))
    (ou:IsOpen U) (ov:IsOpen V) (smooth:ContDiffOn ℝ ∞ u V)
    (w:{r:ℝ // 0<r}) (collar:∀ x∈U,Metric.closedBall x (w:ℝ)⊆V)
    (L B:ℝ) (hL:0≤L) (hB:0≤B)
    (low:∀ x∈V,‖u x‖≤L)
    (high:∀ j≤J,∀ x∈V,(w:ℝ)^(m+1+j)*‖iteratedFDeriv ℝ (m+1+j) u x‖≤B) :
    let K := fixedSmoothingKernel (volume:Measure (E n₁)) 1 zero_lt_one m
    WeightedJetBound J w U u
      (L*kernelGainConstant volume K J+B*kernelTailConstant volume K (m+1)) := by
  intro K
  let base := normalizedSmoothingBase (volume:Measure (E n₁)) 1 zero_lt_one
  have ks := fixedSmoothingKernel_spec (volume:Measure (E n₁)) 1 zero_lt_one m
  have bs := normalizedSmoothingBase_spec (volume:Measure (E n₁)) 1 zero_lt_one
  have sm : ContDiff ℝ ∞ K := ks.1
  have cc : HasCompactSupport K := ks.2.1
  have keep : tsupport K⊆Metric.ball (0:E n₁) 1 := ks.2.2.1
  have sub : U⊆V := fun x hx => collar x hx (Metric.mem_closedBall_self w.property.le)
  have seg (x:E n₁) (hx:x∈U) (y:E n₁) (hy:y∈tsupport K) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      x-t • ((w:ℝ) • y)∈V := by
    apply collar x hx
    rw [Metric.mem_closedBall,dist_eq_norm]
    rw [show x-t • ((w:ℝ) • y)-x=-(t • ((w:ℝ) • y)) by abel]
    simp only [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,abs_of_pos w.property]
    have vy : ‖y‖≤1 := (show ‖y‖<1 by simpa only [Metric.mem_ball,dist_zero_right] using keep hy).le
    exact (mul_le_of_le_one_left (mul_nonneg w.property.le (norm_nonneg y)) ht.2).trans
      (mul_le_of_le_one_right w.property.le vy)
  have window (x:E n₁) (hx:x∈U) (y:E n₁) (hy:y∈tsupport K) : x-(w:ℝ)•y∈V := by
    simpa only [one_smul] using seg x hx y hy 1 (by simp)
  have gain := kernelGainConstant_nonneg (volume:Measure (E n₁)) K J
  have tail := kernelTailConstant_nonneg (volume:Measure (E n₁)) K (m+1)
  refine ⟨add_nonneg (mul_nonneg hL gain) (mul_nonneg hB tail),?_⟩
  intro j hj x hx
  let f₀ := signedSmoothing volume K (w:ℝ) u
  let weight := (w:ℝ)^(m+1+j)
  have wp : 0<weight := pow_pos w.property _
  have sampler := signedSmoothing_local_derivative_gain volume sm cc ou ov smooth.continuousOn
    w.property window L hL low j hx
  have topBound (y:E n₁) (hy:y∈Function.support K) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ (m+1+j) u (x-t • ((w:ℝ) • y))‖≤B/weight := by
    apply (le_div_iff₀ wp).mpr
    simpa only [weight,mul_comm _ ((w:ℝ)^(m+1+j))] using high j hj _ (seg x hx y (subset_tsupport K hy) t ht)
  have error := signedSmoothing_derivative_error_le volume bs.1 bs.2.1 bs.2.2.1 m m j le_rfl
    ou ov sub smooth (w:ℝ) seg hx (B/weight) topBound
  have Ssmooth := signedSmoothing_contDiffOn volume sm cc ou ov smooth (w:ℝ) window
  change ‖iteratedFDeriv ℝ j (f₀-u) x‖≤_ at error
  rw [iteratedFDeriv_sub_apply ((Ssmooth.contDiffAt (ou.mem_nhds hx)).of_le (by simp))
    ((smooth.contDiffAt (ov.mem_nhds (sub hx))).of_le (by simp))] at error
  have sj : 0≤(w:ℝ)^j := pow_nonneg w.property.le _
  have price₀ : (w:ℝ)^j*‖iteratedFDeriv ℝ j f₀ x‖≤L*kernelGainConstant volume K J := by
    calc
      _ ≤ (w:ℝ)^j*((L*((w:ℝ)⁻¹)^j)*∫ y,‖iteratedFDeriv ℝ j K y‖) :=
        mul_le_mul_of_nonneg_left sampler sj
      _ = L*∫ y,‖iteratedFDeriv ℝ j K y‖ := by rw [inv_pow]; field_simp [w.property.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (kernelDerivative_L1_le_gainConstant volume K hj) hL
  have price₁ : (w:ℝ)^j*‖iteratedFDeriv ℝ j f₀ x-iteratedFDeriv ℝ j u x‖≤
      B*kernelTailConstant volume K (m+1) := by
    let mom := ∫ y,|K y| * ‖y‖^(m+1)
    calc
      _ ≤ (w:ℝ)^j*((B/weight*|(w:ℝ)| ^ (m+1)/(m.factorial:ℝ))*mom) :=
        mul_le_mul_of_nonneg_left error sj
      _ = B*(mom/(m.factorial:ℝ)) := by
        dsimp only [weight]
        rw [abs_of_pos w.property,pow_add _ (m+1) j]
        have fact : (m.factorial:ℝ)≠0 := by positivity
        field_simp [w.property.ne',fact] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (moment_le_kernelTailConstant volume K (Nat.lt_succ_self m)) hB
  have triangle : ‖iteratedFDeriv ℝ j u x‖ ≤
      ‖iteratedFDeriv ℝ j f₀ x‖+‖iteratedFDeriv ℝ j f₀ x-iteratedFDeriv ℝ j u x‖ := by
    simpa only [sub_sub_cancel] using
      norm_sub_le (iteratedFDeriv ℝ j f₀ x) (iteratedFDeriv ℝ j f₀ x-iteratedFDeriv ℝ j u x)
  refine (mul_le_mul_of_nonneg_left triangle sj).trans ?_
  rw [mul_add]
  exact add_le_add price₀ price₁

open MeasureTheory in
/-- On either prescribed grid band, the wavelength and the interior collar
are read at the same state. The top table is consulted only through the
displayed grade. The numerical price is independent of that state. -/
theorem normalized_native_curvature_on_feedback_bands {n₁:ℕ} {X₁ ι₁:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype ι₁]
    (A:BufferedScalarAtlas ι₁ n₁ X₁) (c:ι₁→E n₁) (s:{r:ℝ // 0<r}) (small:(s:ℝ)≤1)
    (blocks:ℕ→TransferBlock) (g:Reference.Draft.Metric n₁ X₁) (F:X₁→E (criticalDim n₁))
    (μ L α low:ℝ) (stage:ℕ) (p:PhysicalIterationState (n:=n₁) (M:=X₁))
    (standard:PhysicalIterationStandard A c s small blocks g F ((s:ℝ)*μ) stage p)
    (data:PhysicalAnalyticState A c s blocks g F μ L α low stage p)
    (exp:(blocks stage).ε=blockExponent stage/2048) (par:PhysicalFeedbackParameters n₁ stage)
    (x:ℝ) (label:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (J:ℕ) (grade:J+514≤(blocks (stage+1)).grade) (i:ι₁) :
    let h := p.amplitude
    let w := p.width*h^(blocks stage).ε
    let u := w*h^(blockExponent stage/1024)
    let t := Real.sqrt (h^x)
    let σ := (s:ℝ)*μ
    let current := installedPosition F p.position σ
    let demand := originalTransferDemand g current σ p.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas A c s small
    let pair := smoothedCorrectionPair (blocks stage).grade w native.part native.chart native.cutoff p.position demand
    let Fbar := installedPosition F pair.1 σ
    let fn := nativePosition (Fbar ∘ ((A.chart i).symm : E n₁→X₁)) (c i) s
    let P := max L 1
    let K := fixedSmoothingKernel (volume:Measure (E n₁)) 1 zero_lt_one 511
    let price := P*kernelGainConstant volume K J + kernelTailConstant volume K 512
    ∀ (U V:Set (E n₁)),IsOpen U → IsOpen V → V⊆A.observationSet c s i∩(native.chart i).target →
      (∀ y∈U,Metric.closedBall y u⊆V) →
      (∀ k≤J,∀ y∈U,t^k*(|μ⁻¹| * ‖iteratedFDeriv ℝ (k+3) fn y‖)≤|μ⁻¹| * price) ∧
      ∀ η:ℝ,0<η →
        h≤fixedSourceThreshold (|μ⁻¹| * price) (physicalFeedbackMargin stage-blockExponent stage/1024) η →
        ∀ k≤J,0<k → ∀ y∈U,t^k*(|μ⁻¹| * ‖iteratedFDeriv ℝ (k+3) fn y‖)≤η := by
  intro h w u t σ current demand native pair Fbar fn P K price U V ou ov observed collar
  obtain ⟨hw,_,hu,_,ht,tu,hgain,fine,absorbed,threshold⟩ :=
    native_feedback_interpolation_window standard exp par x label
  let field := iteratedFDeriv ℝ 3 fn
  have package := data.native_tables small
  have smoothG : ContDiffOn ℝ ∞ (Fbar ∘ ((native.chart i).symm : E n₁→X₁)) V := by
    intro z hz
    exact (((package.1 ((native.chart i).symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas (native.maximal i) (observed hz).2)).contDiffAt).contDiffWithinAt
  have smoothFn : ContDiffOn ℝ ∞ fn V := by
    change ContDiffOn ℝ ∞ (fun z=> (s:ℝ)⁻¹ • ((Fbar ∘ ((native.chart i).symm : E n₁→X₁)) z -
      Fbar ((A.chart i).symm (c i)))) V
    exact (smoothG.sub (contDiffOn_const (c:=Fbar ((A.chart i).symm (c i))))).const_smul ((s:ℝ)⁻¹)
  have smoothField : ContDiffOn ℝ ∞ field V := fun z hz =>
    ((smoothFn.contDiffAt (ov.mem_nhds hz)).iteratedFDeriv_right (by simp)).contDiffWithinAt
  have val (z:E n₁) (hz:z∈V) : ‖field z‖≤P := by
    have paid := (package.2.2 i z (observed hz).1).2.1 2 le_rfl
    exact (show ‖field z‖≤L by simpa only [field,norm_iteratedFDeriv_fderiv] using paid).trans (le_max_left _ _)
  have highest (k:ℕ) (hk:k≤J) (z:E n₁) (hz:z∈V) :
      u^(511+1+k)*‖iteratedFDeriv ℝ (511+1+k) field z‖≤1 := by
    have nativeOrder := (package.2.2 i z (observed hz).1).2.2.1 (512+k+2) (by omega) (by omega)
    have weighted : w^(512+k+1)*‖iteratedFDeriv ℝ (512+k) field z‖≤1 := by
      have hpow : (512+k+2:ℕ)-1=512+k+1 := by omega
      have hder : (512+k+2:ℕ)+1=512+k+3 := by omega
      simpa only [field,norm_iteratedFDeriv_iteratedFDeriv,norm_iteratedFDeriv_fderiv,hpow,hder] using nativeOrder
    have coeff : 0≤(u/w)^(512+k)/w := div_nonneg (pow_nonneg (div_nonneg hu.le hw.le) _) hw.le
    calc
      _ = ((u/w)^(512+k)/w)*(w^(512+k+1)*‖iteratedFDeriv ℝ (512+k) field z‖) := by
        have cancel : ((u/w)^(512+k)/w)*w^(512+k+1) = u^(512+k) := by
          rw [pow_succ' w (512+k),← mul_assoc,div_mul_cancel₀ _ hw.ne',← mul_pow,div_mul_cancel₀ _ hw.ne']
        rw [← mul_assoc ((u/w)^(512+k)/w) (w^(512+k+1)),cancel]
      _ ≤ ((u/w)^(512+k)/w)*1 := mul_le_mul_of_nonneg_left weighted coeff
      _ ≤ 1 := by rw [mul_one]; exact (div_le_one hw).mpr (absorbed k)
  have hP : 0≤P := zero_le_one.trans (le_max_right _ _)
  have bnd := native_intermediate_material_jets 511 J field U V ou ov smoothField
    ⟨u,hu⟩ collar P 1 hP zero_le_one val highest
  have paid : WeightedJetBound J ⟨u,hu⟩ U field price := by simpa only [one_mul] using bnd
  have hf : 0≤|μ⁻¹| * price := mul_nonneg (abs_nonneg _) paid.1
  have ratio : t/u≤1 := (div_le_one hu).mpr tu
  have ratio₀ : 0≤t/u := div_nonneg ht.le hu.le
  have scaled (k:ℕ) (hk:k≤J) (y:E n₁) (hy:y∈U) :
      t^k*(|μ⁻¹| * ‖iteratedFDeriv ℝ (k+3) fn y‖)≤(t/u)^k*(|μ⁻¹| * price) := by
    have now : u^k*‖iteratedFDeriv ℝ (k+3) fn y‖≤price := by
      simpa only [field,norm_iteratedFDeriv_iteratedFDeriv] using paid.2 k hk y hy
    calc
      _ = (t/u)^k*(|μ⁻¹| * (u^k*‖iteratedFDeriv ℝ (k+3) fn y‖)) := by
        have cancel : (t/u)^k*u^k = t^k := by rw [← mul_pow,div_mul_cancel₀ _ hu.ne']
        rw [mul_left_comm |μ⁻¹| (u^k),← mul_assoc ((t/u)^k) (u^k),cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left now (abs_nonneg _)) (pow_nonneg ratio₀ _)
  refine ⟨?_,?_⟩
  · intro k hk y hy
    exact (scaled k hk y hy).trans ((mul_le_mul_of_nonneg_right
      (pow_le_one₀ ratio₀ ratio) hf).trans_eq (one_mul _))
  · intro η hη fit k hk positive y hy
    have pow : (t/u)^k≤t/u := by
      simpa only [pow_one] using pow_le_pow_of_le_one ratio₀ ratio positive
    exact (scaled k hk y hy).trans ((mul_le_mul_of_nonneg_right pow hf).trans
      (by simpa only [mul_comm (|μ⁻¹| * price)] using threshold (|μ⁻¹| * price) hf η hη fit))


/-- On the original finite polar cover, the gap from the one-eighth room
to its one-quarter observation collar is chosen before the terminal width,
center coordinates and feedback state. -/
theorem FundedPolarChartCover.native_interpolation_collars {n₁ m₁:ℕ} {X₁ ι₁ Z:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁]
    [T2Space X₁] [CompactSpace X₁] [BoundarylessManifold 𝓘(ℝ,E n₁) X₁] [Fintype ι₁]
    {A:BufferedScalarAtlas ι₁ n₁ X₁} {collars:PrefixChartCollars A m₁} {patch:Z→Set X₁}
    (rooms:FundedPolarChartCover A collars patch) :
    ∃ gap>0,∀ a∈rooms.centers,∀ (centers:ι₁→E n₁) (s:{r:ℝ // 0<r}) (small:(s:ℝ)≤1),
      let i := rooms.chart a
      let point := fun z:E n₁=>centers i+(s:ℝ) • z
      let outer := point ⁻¹' Metric.ball (A.chart i a) (rooms.radius a/4)
      let inner := point ⁻¹' Metric.ball (A.chart i a) (rooms.radius a/8)
      let native := TransferAtlas.ofBufferedScalarAtlas A centers s small
      IsOpen inner ∧ IsOpen outer ∧ outer⊆A.observationSet centers s i∩(native.chart i).target ∧
      ∀ u:ℝ,u≤gap → ∀ x∈inner,Metric.closedBall x u⊆outer := by
  classical
  obtain ⟨gap,hgap,paid⟩ := positive_floor_on_finset (fun a:X₁=>rooms.radius a/8)
    (fun a=>div_pos (rooms.positive a) (by norm_num)) rooms.centers
  refine ⟨gap,hgap,?_⟩
  intro a ha centers s small i point outer inner native
  have continuous : Continuous point := by
    have hs : Continuous (fun z : E n₁ => (s:ℝ) • z) := continuous_const_smul (s:ℝ)
    exact (show Continuous (fun _ : E n₁ => centers i) from continuous_const).add hs
  refine ⟨Metric.isOpen_ball.preimage continuous,Metric.isOpen_ball.preimage continuous,?_,?_⟩
  · intro z hz
    have rpos := rooms.positive a
    have big : point z∈Metric.closedBall (A.chart i a) (rooms.radius a) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (show rooms.radius a/4≤rooms.radius a by linarith) hz)
    have supported := rooms.supported a _ big
    refine ⟨?_,collars.patch_target i supported.1⟩
    change z∈tsupport (nativeOuterCutoff (A.cutoff i) (centers i) s)
    rw [nativeOuterCutoff_tsupport]
    exact subset_tsupport _ (supported.2.1.trans_ne one_ne_zero)
  · intro u bound y hy z hz
    have movement : Dist.dist (point z) (point y)≤gap := by
      have dst : ‖z-y‖≤u := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
      calc
        _ = (s:ℝ)*‖z-y‖ := by
          rw [dist_eq_norm,show point z-point y=(s:ℝ) • (z-y) by dsimp only [point]; rw [smul_sub]; abel,
            norm_smul,Real.norm_eq_abs,abs_of_pos s.property]
        _ ≤ ‖z-y‖ := mul_le_of_le_one_left (norm_nonneg _) small
        _ ≤ _ := dst.trans bound
    have close : Dist.dist (point y) (A.chart i a)<rooms.radius a/8 := hy
    have step := dist_triangle (point z) (point y) (A.chart i a)
    change Dist.dist (point z) (A.chart i a)<rooms.radius a/4
    linarith only [step,movement,close,paid a ha]

/-- At the unchanged state, the fixed-source entry cap pays the entire
spatial moment radius inside an earlier material collar. -/
theorem native_interpolation_buffer_fee {h w x gap:ℝ} (hh:0<h) (hw:w≤1) (hx:0<x)
    (positive:0<gap) (entry:h≤fixedSourceThreshold 1 (x/1024) gap) :
    w*h^(x/1024)≤gap := by
  obtain ⟨_,_,pay⟩ := fixedSourceThreshold_spec (show 0≤(1:ℝ) by norm_num)
    (div_pos hx (by norm_num) : 0<x/1024) positive
  have paid := pay h 1 hh entry zero_lt_one le_rfl 1 le_rfl 1 (by norm_num) le_rfl
  have fits : h^(x/1024)≤gap := by simpa only [one_mul,mul_one,pow_one] using paid
  exact (mul_le_of_le_one_left (Real.rpow_nonneg hh.le _) hw).trans fits

open MeasureTheory in
/-- Before the state and both wavelength bands, one entry cap pays both
the original spatial collar and all positive curvature jets through J.
The statement can be applied to an already prescribed h exactly when that
entry inequality is available for it. -/
theorem FundedPolarChartCover.feedback_curvature_on_original_rooms {n₁ m₁:ℕ} {X₁ ι₁ Z:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁]
    [T2Space X₁] [CompactSpace X₁] [BoundarylessManifold 𝓘(ℝ,E n₁) X₁] [Fintype ι₁]
    {A:BufferedScalarAtlas ι₁ n₁ X₁} {collars:PrefixChartCollars A m₁} {patch:Z→Set X₁}
    (rooms:FundedPolarChartCover A collars patch) :
    ∃ gap>0,∀ (stage J:ℕ) (μ L η:ℝ),0<η →
      let K := fixedSmoothingKernel (volume:Measure (E n₁)) 1 zero_lt_one 511
      let price := (max L 1)*kernelGainConstant volume K J+kernelTailConstant volume K 512
      let gain := physicalFeedbackMargin stage-blockExponent stage/1024
      let cap := min (fixedSourceThreshold 1 (blockExponent stage/1024) gap)
        (fixedSourceThreshold (|μ⁻¹| * price) gain η)
      0<cap ∧ ∀ (a:X₁),a∈rooms.centers → ∀ (c:ι₁→E n₁) (s:{r:ℝ // 0<r}) (small:(s:ℝ)≤1)
        (blocks:ℕ→TransferBlock) (g:Reference.Draft.Metric n₁ X₁) (F:X₁→E (criticalDim n₁))
        (α low:ℝ) (p:PhysicalIterationState (n:=n₁) (M:=X₁)),
        PhysicalIterationStandard A c s small blocks g F ((s:ℝ)*μ) stage p →
        PhysicalAnalyticState A c s blocks g F μ L α low stage p →
        (blocks stage).ε=blockExponent stage/2048 → J+514≤(blocks (stage+1)).grade → p.amplitude≤cap →
        ∀ (par:PhysicalFeedbackParameters n₁ stage) (x:ℝ),
          (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          let i := rooms.chart a
          let U := (fun z:E n₁=>c i+(s:ℝ)•z) ⁻¹' Metric.ball (A.chart i a) (rooms.radius a/8)
          let β := p.width*p.amplitude^(blocks stage).ε
          let σ := (s:ℝ)*μ
          let current := installedPosition F p.position σ
          let demand := originalTransferDemand g current σ p.amplitude
          let nat := TransferAtlas.ofBufferedScalarAtlas A c s small
          let pair := smoothedCorrectionPair (blocks stage).grade β nat.part nat.chart nat.cutoff p.position demand
          let Fbar := installedPosition F pair.1 σ
          let fn := nativePosition (Fbar ∘ ((A.chart i).symm : E n₁→X₁)) (c i) s
          let t := Real.sqrt (p.amplitude^x)
          (∀ k≤J,∀ y∈U,t^k*(|μ⁻¹| * ‖iteratedFDeriv ℝ (k+3) fn y‖)≤|μ⁻¹| * price) ∧
          ∀ k≤J,0<k → ∀ y∈U,t^k*(|μ⁻¹| * ‖iteratedFDeriv ℝ (k+3) fn y‖)≤η := by
  obtain ⟨gap,hgap,room⟩ := FundedPolarChartCover.native_interpolation_collars rooms
  refine ⟨gap,hgap,?_⟩
  intro stage J μ L η hη K price gain cap
  have x₀ := blockExponent_pos stage
  have gainPos : 0<gain := by dsimp only [gain,physicalFeedbackMargin]; linarith only [x₀]
  have Ppos : 0≤max L 1 := zero_le_one.trans (le_max_right _ _)
  have pricePos : 0≤price := add_nonneg (mul_nonneg Ppos (kernelGainConstant_nonneg volume K J))
    (kernelTailConstant_nonneg volume K 512)
  refine ⟨lt_min (fixedSourceThreshold_spec (by norm_num : 0≤(1:ℝ)) (div_pos x₀ (by norm_num)) hgap).1
    (fixedSourceThreshold_spec (mul_nonneg (abs_nonneg μ⁻¹) pricePos) gainPos hη).1,?_⟩
  intro a ha c s small blocks g F α low p standard data exp grade entry par x label
    i U β σ current demand nat pair Fbar fn t
  obtain ⟨ou,ov,observed,collar⟩ := room a ha c s small
  have width := native_feedback_interpolation_window standard exp par x label
  have fit := native_interpolation_buffer_fee p.positive width.2.1 x₀ hgap (entry.trans (min_le_left _ _))
  obtain ⟨bounded,decay⟩ := normalized_native_curvature_on_feedback_bands A c s small blocks g F
    μ L α low stage p standard data exp par x label J grade i U _ ou ov observed (collar _ fit)
  exact ⟨bounded,decay η hη (entry.trans (min_le_right _ _))⟩

open MeasureTheory GlobalEmbedding.Offline in
/-- At the feedback length the original complete derivative of the row has the
center price up to η. The fourth intermediate ball is used for the actual
smooth row and its low and high derivatives. The conclusion uses the closed
ball of the prescribed fine length and does not use a radius from continuity. -/
theorem normal_derivative_on_feedback_ball {d:ℕ} {S Y:Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y]
    (F:E d→S→L[ℝ]Y) (y:E d) (J:ℕ) (ord:1≤J) (w u t:{r:ℝ // 0<r})
    (tu:(t:ℝ)≤u) (gain:∀ k:ℕ,((u:ℝ)/(w:ℝ))^(512+k)≤w)
    (B A C η:ℝ) (hη:0<η)
    (smooth:ContDiffOn ℝ ∞ F (Metric.ball y (4*(u:ℝ))))
    (low:∀z∈Metric.ball y (4*(u:ℝ)),‖fderiv ℝ F z‖≤B)
    (hB:0≤B) (center:‖fderiv ℝ F y‖≤A)
    (high:WeightedJetBound (J+513) w (Metric.ball y (4*(u:ℝ))) F C) :
    let kernel := fixedSmoothingKernel (volume:Measure (E d)) 1 zero_lt_one 511
    let R := B*kernelGainConstant volume kernel J+C*kernelTailConstant volume kernel 512
    (1+R)*((t:ℝ)/(u:ℝ))≤η →
      (∀z∈Metric.closedBall y (t:ℝ),‖fderiv ℝ F z-fderiv ℝ F y‖≤η) ∧
      WeightedJetBound J t (Metric.closedBall y (t:ℝ)) (fderiv ℝ F) (A+η) := by
  intro kernel R entry
  let U := Metric.ball y (2*(u:ℝ))
  let V := Metric.ball y (4*(u:ℝ))
  have opU : IsOpen U := Metric.isOpen_ball
  have opV : IsOpen V := Metric.isOpen_ball
  have collar (z:E d) (hz:z∈U) : Metric.closedBall z (u:ℝ)⊆V := by
    intro p hp
    have near₀ : Dist.dist p z≤(u:ℝ) := hp
    have old : Dist.dist z y<2*(u:ℝ) := hz
    change Dist.dist p y<4*(u:ℝ)
    linarith only [dist_triangle p z y,near₀,old,u.property]
  have fine (k:ℕ) (hk:k≤J) (z:E d) (hz:z∈V) :
      (u:ℝ)^(511+1+k)*‖iteratedFDeriv ℝ (511+1+k) (fderiv ℝ F) z‖≤C := by
    have fee := high.2 (512+k+1) (by omega) z hz
    have inv := gain k
    rw [div_pow] at inv
    have p := (div_le_iff₀ (pow_pos w.property (512+k))).mp inv
    have step : (u:ℝ)^(512+k)≤(w:ℝ)^(512+k+1) := by
      rw [pow_succ]
      simpa only [mul_comm (w:ℝ) ((w:ℝ)^(512+k))] using p
    rw [norm_iteratedFDeriv_fderiv]
    exact (mul_le_mul_of_nonneg_right step (norm_nonneg _)).trans fee
  have df := smooth.fderiv_of_isOpen opV (m:=∞) (by simp)
  have interp := native_intermediate_material_jets 511 J (fderiv ℝ F) U V opU opV
    df u collar B C hB high.1 low fine
  have into : Metric.closedBall y (u:ℝ)⊆U := fun z hz =>
    show Dist.dist z y<2*(u:ℝ) from lt_of_le_of_lt hz (by linarith only [u.property])
  have coarse : WeightedJetBound (max 1 J) u (Metric.closedBall y (u:ℝ)) (fderiv ℝ F) R :=
    ⟨interp.1,fun k hk z hz=>interp.2 k (hk.trans (max_le ord le_rfl)) z (into hz)⟩
  have hv (z:E d) (hz:z∈Metric.closedBall y (u:ℝ)) : z∈V :=
    collar z (into hz) (Metric.mem_closedBall_self u.property.le)
  have diff := fun z (hz:z∈Metric.closedBall y (u:ℝ)) =>
    (df.contDiffAt (opV.mem_nhds (hv z hz))).differentiableAt (by simp)
  have buy := normal_row_price_on_refined_ball (fderiv ℝ F) y J u (u:ℝ) u.property R
    coarse diff A η center hη
  apply buy.2 t
  refine le_min tu (le_min tu ?_)
  have denom : 0<1+R := by linarith only [coarse.1]
  apply (le_div_iff₀ denom).mpr
  have paid := (div_le_iff₀ u.property).mp
    (show ((t:ℝ)*(1+R))/(u:ℝ)≤η from by
      calc _ = (1+R)*((t:ℝ)/(u:ℝ)) := by ring
           _ ≤ η := entry)
  exact paid


/-- The same scalar entrance pays the radius and the variation of a field with a
fixed unweighted first-derivative price. It applies to either physical band,
also when the closed ball is enlarged by a fixed factor. -/
theorem feedback_frame_radius_cap (stage:ℕ) (b Q gap η:ℝ)
    (hb:0<b) (hQ:0≤Q) (hg:0<gap) (hη:0<η) :
    ∃ entry>0,∀ {h x:ℝ},0<h → h≤1 → h≤entry → blockExponent stage≤x →
      let d:=b*Real.sqrt (h^x)
      0<d ∧ d≤1 ∧ d≤gap ∧ Q*d≤η := by
  let K:=b*(1+Q)
  let e:=blockExponent stage/2
  let ε:=min 1 (min gap η)
  have hK : 0≤K := mul_nonneg hb.le (by linarith)
  have he : 0<e := half_pos (blockExponent_pos stage)
  have eps : 0<ε := lt_min zero_lt_one (lt_min hg hη)
  obtain ⟨positive,_,pay⟩ := fixedSourceThreshold_spec hK he eps
  refine ⟨fixedSourceThreshold K e ε,positive,?_⟩
  intro h x hh unit enter bigger d
  have a := pay h 1 hh enter zero_lt_one le_rfl 1 le_rfl K hK le_rfl
  have fee : h^e*K≤ε := by simpa only [one_mul,mul_one,pow_one] using a
  have root : Real.sqrt (h^x)=h^(x/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    congr 1
    ring
  have cash : Real.sqrt (h^x)≤h^e := by
    rw [root]
    exact Real.rpow_le_rpow_of_exponent_ge hh unit (by dsimp only [e]; linarith)
  have hd : 0<d := mul_pos hb (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _))
  have joint : (1+Q)*d≤ε := by
    calc _ = Real.sqrt (h^x)*K := by dsimp only [d,K]; ring
         _ ≤ h^e*K := mul_le_mul_of_nonneg_right cash hK
         _ ≤ ε := fee
  have radius : d≤ε := (le_mul_of_one_le_left hd.le (by linarith : 1≤1+Q)).trans joint
  have both : ε≤min gap η := min_le_right _ _
  exact ⟨hd,radius.trans (min_le_left _ _),radius.trans (both.trans (min_le_left _ _)),
    (mul_le_mul_of_nonneg_right (by linarith : Q≤1+Q) hd.le).trans (joint.trans (both.trans (min_le_right _ _)))⟩


/-- Both Gaussian displacement bands, including the coarse flight and an
additional loss through twice the sampled eta, fit one common exponent. -/
theorem gaussian_flight_exponent {n₁ stage:ℕ} (par:PhysicalFeedbackParameters n₁ stage)
    {x loss:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (lossPaid:loss≤2*par.η) :
    blockExponent stage-blockExponent stage/256≤x-2*par.β-2*loss := by
  have e := blockExponent_pos stage
  have nβ : 0≤(n₁:ℝ)*par.β := mul_nonneg (Nat.cast_nonneg _) par.beta_pos.le
  have det := par.determinant_loss
  dsimp only [physicalFeedbackMargin] at det
  have lower : blockExponent stage≤x := by rcases band with h | h <;> rw [h] <;> linarith only [par.beta_pos]
  nlinarith only [par.fine_width,lower,lossPaid,det,nβ,e]

/-- The fixed wavelengths and the interval of squared exponents used for
Gaussian displacement share the same finite moment estimate. -/
def sampledFeedbackBand {n₁ stage:ℕ} (flight:Bool) (par:PhysicalFeedbackParameters n₁ stage)
    (z:ℝ) : Prop := if flight then blockExponent stage-blockExponent stage/256≤z
    else z=blockExponent stage ∨ z=blockExponent stage+2*par.β

theorem sampledFeedbackBand.floor {n₁ stage:ℕ} {flight:Bool} {par:PhysicalFeedbackParameters n₁ stage}
    {z:ℝ} (hz:sampledFeedbackBand flight par z) : blockExponent stage-blockExponent stage/256≤z := by
  cases flight with
  | true => exact hz
  | false =>
    change z=blockExponent stage ∨ z=blockExponent stage+2*par.β at hz
    obtain h | h := hz <;> rw [h] <;> linarith only [blockExponent_pos stage,par.beta_pos]

theorem gaussian_flight_wavelength {h x β loss:ℝ} (positive:0<h) :
    Real.sqrt (h^(x-2*β-2*loss))=h^(x/2-β-loss) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul positive.le]
  congr 1
  ring

/-- The complete moment estimate on the enlarged material flight. Its entrance
uses one exponent for both angular bands and for all permitted Gaussian losses. -/
theorem native_flight_interpolation_window {n₁:ℕ} {X₁ i₁:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype i₁]
    {A:BufferedScalarAtlas i₁ n₁ X₁} {c:i₁→E n₁} {s:{r:ℝ // 0<r}} {small:(s:ℝ)≤1}
    {blocks:ℕ→TransferBlock} {g:Reference.Draft.Metric n₁ X₁} {F:X₁→E (criticalDim n₁)}
    {μ:ℝ} {stage:ℕ} {p:PhysicalIterationState (n:=n₁) (M:=X₁)}
    (standard:PhysicalIterationStandard A c s small blocks g F ((s:ℝ)*μ) stage p)
    (exp:(blocks stage).ε=blockExponent stage/2048) (par:PhysicalFeedbackParameters n₁ stage)
    (z:ℝ) (paid:blockExponent stage-blockExponent stage/256≤z) :
    let h:=p.amplitude
    let w:=p.width*h^(blocks stage).ε
    let a:=blockExponent stage/1024
    let u:=w*h^a
    let t:=Real.sqrt (h^z)
    let gain:=physicalFeedbackMargin stage-a-blockExponent stage/512
    0<w ∧ w≤1 ∧ 0<u ∧ u≤w ∧ 0<t ∧ t≤u ∧ 0<gain ∧ t/u≤h^gain ∧
      (∀ k:ℕ,(u/w)^(512+k)≤w) ∧ ∀ M₁:ℝ,0≤M₁ → ∀ η:ℝ,0<η →
        h≤fixedSourceThreshold M₁ gain η → M₁*(t/u)≤η := by
  intro h w a u t gain
  obtain ⟨hw,hwu,hu,huw,_,_,_,_,moments,_⟩ :=
    native_feedback_interpolation_window standard exp par (blockExponent stage) (Or.inl rfl)
  have hh:0<h:=p.positive
  have h1:h≤1:=p.small.le
  have hg:0<gain:=by
    dsimp only [gain,a,physicalFeedbackMargin]
    linarith only [blockExponent_pos stage]
  have wEq : w=h^(p.incomingExponent+(blocks stage).ε) := (Real.rpow_add hh _ _).symm
  have uEq : u=h^(p.incomingExponent+(blocks stage).ε+a) :=
    (congrArg (fun r:ℝ=>r*h^a) wEq).trans (Real.rpow_add hh _ _).symm
  have rt:t=h^(z/2) := by
    dsimp only [t]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    congr 1
    ring
  have ht:0<t := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have gap:=standard.feedback_margin exp
  have ratio:t/u≤h^gain:=by
    rw [rt,uEq,←Real.rpow_sub hh]
    apply Real.rpow_le_rpow_of_exponent_ge hh h1
    dsimp only [gain]
    linarith only [gap,paid]
  have tu:t≤u:=(div_le_one hu).mp (ratio.trans (Real.rpow_le_one hh.le h1 hg.le))
  refine ⟨hw,hwu,hu,huw,ht,tu,hg,ratio,moments,?_⟩
  intro M₁ hM η hη booked
  obtain ⟨_,_,pay⟩:=fixedSourceThreshold_spec hM hg hη
  exact (mul_le_mul_of_nonneg_left ratio hM).trans (by
    simpa only [one_mul,mul_one,pow_one,mul_comm M₁] using
      pay h 1 hh booked zero_lt_one le_rfl 1 le_rfl M₁ hM le_rfl)

/-- The value and the unweighted first-derivative fee on the same larger ball. -/
theorem feedback_flight_radius_cap (stage:ℕ) (b Q gap η:ℝ)
    (hb:0<b) (hQ:0≤Q) (hg:0<gap) (hη:0<η) :
    ∃ entry>0,∀ {h z:ℝ},0<h → h≤1 → h≤entry →
      blockExponent stage-blockExponent stage/256≤z →
      let d:=b*Real.sqrt (h^z)
      0<d ∧ d≤1 ∧ d≤gap ∧ Q*d≤η := by
  let a:ℝ:=(blockExponent stage-blockExponent stage/256)/2
  have ha:0<a:=by dsimp only [a]; linarith only [blockExponent_pos stage]
  let fee:=b*(1+Q)
  have pos:0≤fee:=mul_nonneg hb.le (by linarith)
  let eps:=min 1 (min gap η)
  have hep:0<eps:=lt_min zero_lt_one (lt_min hg hη)
  obtain ⟨p,_,pay⟩:=fixedSourceThreshold_spec pos ha hep
  refine ⟨fixedSourceThreshold fee a eps,p,?_⟩
  intro h z hh one threshold hz d
  have cash:h^a*fee≤eps := by
    simpa only [one_mul,mul_one,pow_one] using pay h 1 hh threshold zero_lt_one le_rfl 1 le_rfl fee pos le_rfl
  have root:Real.sqrt (h^z)=h^(z/2):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    congr 1
    ring
  have small:Real.sqrt (h^z)≤h^a := by
    rw [root]
    exact Real.rpow_le_rpow_of_exponent_ge hh one (by dsimp only [a]; linarith only [hz])
  have hd:0<d := mul_pos hb (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _))
  have both:(1+Q)*d≤eps:=by
    calc _ = Real.sqrt (h^z)*fee := by dsimp only [d,fee]; ring
         _ ≤ _ := (mul_le_mul_of_nonneg_right small pos).trans cash
  have radius:d≤eps := (le_mul_of_one_le_left hd.le (by linarith : 1≤1+Q)).trans both
  exact ⟨hd,radius.trans (min_le_left _ _),radius.trans ((min_le_right _ _).trans (min_le_left _ _)),
    (mul_le_mul_of_nonneg_right (by linarith : Q≤1+Q) hd.le).trans
      (both.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

/-- A positive-order receipt through N+1 supplies the Hessian row at N, as
well as the original first-derivative reference rows on the same map.
The initial amplitude is kept fixed. -/
theorem funded_feedback_reference_tables {n₁:ℕ} {X₁ i₁:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype i₁]
    (A:BufferedScalarAtlas i₁ n₁ X₁) (c:i₁→E n₁) (s:{r:ℝ // 0<r}) (F:X₁→E (criticalDim n₁))
    (smooth:ContMDiff 𝓘(ℝ,E n₁) 𝓘(ℝ,E (criticalDim n₁)) ∞ F) {N:ℕ} {h₀ ε₀:ℝ}
    (unit:h₀≤1) (exp:0≤ε₀)
    (rows:∀ i z,z∈A.observationSet c s i → ∀ j:ℕ,1≤j → j≤N+1 →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition (F ∘ ((A.chart i).symm:E n₁→X₁)) (c i) s) z‖≤1/2) :
    FeedbackReferenceTables A c s F h₀ ε₀ N := by
  intro h u hp bound hu hu1 i z hz j hj
  have w : 0≤u*h^ε₀:=mul_nonneg hu.le (Real.rpow_nonneg hp.le _)
  have w1 : u*h^ε₀≤1 := mul_le_one₀ hu1 (Real.rpow_nonneg hp.le ε₀)
    (Real.rpow_le_one hp.le (bound.trans unit) exp)
  have factor : (u*h^ε₀)^(j-1)≤1:=pow_le_one₀ w w1
  constructor
  · intro two
    rw [norm_iteratedFDeriv_fderiv,
      nativeReferenceMap_eq_centered_jet A c s F smooth i z hz (j+1) (by omega)]
    exact (mul_le_of_le_one_left (norm_nonneg _) factor).trans
      (rows i z hz j (by omega) (by omega))
  · unfold ShapeResponse.rawHessian
    rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    exact (mul_le_of_le_one_left (norm_nonneg _) factor).trans
      (rows i z hz (j+1) (by omega) (by omega))

end NativeComparisonPrices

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


/-- Both terms of the original spare pulse are retained. The companion
carries a further copy of the slope at its own width. -/
theorem original_pulse_increment_normalized {n₁ N m k₀:ℕ} {X:Type*} [TopologicalSpace X]
    [ChartedSpace (CriticalEmbedding.E n₁) X] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X]
    (data:Recipe X m k₀) (cols:InitialColumns X N m k₀) (h:FiniteInstallationFamily.State X N)
    (e:OpenPartialHomeomorph X (CriticalEmbedding.E n₁))
    (he:e∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X)
    (hF:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E N) ∞ h.F)
    (imm:∀ p,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E N) h.F p))
    (smPhase:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (c y:CriticalEmbedding.E n₁) (s r:{u:ℝ // 0<u}) (L μ:ℝ)
    (pos:0<L) (slope:μ=L*(s:ℝ)) (k:ℕ) :
    let x:=c+(s:ℝ) • y
    let point:=fun t:CriticalEmbedding.E n₁ => x+(r:ℝ) • t
    let prior:=h.F ∘ (e.symm:CriticalEmbedding.E n₁→X)
    let next:=(pulseStep (n:=n₁) data cols h r (L*(r:ℝ))).F ∘ (e.symm:CriticalEmbedding.E n₁→X)
    let old:=nativePosition prior x r
    let wave:=fun z:CriticalEmbedding.E n₁×ℝ=>pulseK data cols h (e.symm (point z.1),z.2)
    let amp:=fun t=>data.pulseAmplitude (e.symm (point t))
    let phase:=nativePhase (data.pulsePhase ∘ (e.symm:CriticalEmbedding.E n₁→X)) x r
    let normal:=PulseStage.normalPosition (2*Real.pi) wave amp phase
    let tangent:=PulseMetric.tangentPosition old (2*Real.pi) wave amp phase
    x∈e.target → ContDiffAt ℝ (k+2:ℕ) next x →
    ContDiffAt ℝ (k+2:ℕ) normal 0 → ContDiffAt ℝ (k+2:ℕ) tangent 0 →
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) (nativePosition next c s) y-
      iteratedFDeriv ℝ (k+2) (nativePosition prior c s) y)=((s:ℝ)/(r:ℝ))^k •
      (iteratedFDeriv ℝ (k+2) normal 0+(L*(r:ℝ)) • iteratedFDeriv ℝ (k+2) tangent 0) := by
  intro x point prior next old wave amp phase normal tangent hx hnext hn ht
  let a:=L*(r:ℝ)
  let profile:=normal+a • tangent
  have sumEq:iteratedFDeriv ℝ (k+2) profile 0=
      iteratedFDeriv ℝ (k+2) normal 0+a • iteratedFDeriv ℝ (k+2) tangent 0 := by
    dsimp only [profile]
    rw [iteratedFDeriv_add_apply (f:=normal) (g:=a • tangent) hn (ht.const_smul a),
      iteratedFDeriv_const_smul_apply (a:=a) (f:=tangent) ht]
  rw [←sumEq]
  have reg:ContDiffAt ℝ (k+2:ℕ) prior x :=
    (((hF (e.symm x)).comp x (contMDiffAt_symm_of_mem_maximalAtlas he hx)).contDiffAt).of_le (by simp)
  apply normalized_native_increment_at_terminal prior next c y s r L μ pos slope k _ reg hnext
  have p0:point 0=x := by simp [point]
  have pSmooth:ContDiffAt ℝ (k+2:ℕ) point 0 :=
    contDiffAt_const.add (contDiffAt_id.const_smul (r:ℝ))
  have hold:ContDiffAt ℝ (k+2:ℕ) old 0 := by
    change ContDiffAt ℝ _ (fun z => (r:ℝ)⁻¹ • (prior (point z)-prior x)) 0
    exact (((p0.symm ▸ reg).comp 0 pSmooth).sub contDiffAt_const).const_smul ((r:ℝ)⁻¹)
  let loc:=PulsePhysicalStage.localMap prior (2*Real.pi) (fun z=>pulseK data cols h (e.symm z.1,z.2))
    (data.pulseAmplitude ∘ (e.symm:CriticalEmbedding.E n₁→X)) (data.pulsePhase ∘ (e.symm:CriticalEmbedding.E n₁→X)) x r a
  apply added_profile_positive_jet old (nativePosition next x r) profile (loc 0) a k hold
    (hn.add (ht.const_smul a))
  have dom:∀ᶠ t in 𝓝 (0:CriticalEmbedding.E n₁),point t∈e.target :=
    pSmooth.continuousAt.tendsto (e.open_target.mem_nhds (p0.symm ▸ hx))
  filter_upwards [dom] with t hit
  change nativePosition next x r t=old t+a • (normal t+a • tangent t)-loc 0
  calc
    _=loc t-loc 0 := pulseStep_native data cols h r a e he hF imm smPhase x t hx hit
    _=_ := by
      change (old t+a • normal t+a^2 • tangent t)-loc 0=_
      rw [smul_add,smul_smul,pow_two]
      abel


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

end TerminalRadiusCancellation

end

section TerminalRadiusCancellation
open Set Module Function Filter Bundle Manifold Matrix MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open Endpoint Convergence Convergence.Smoothing NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference Installation
open Installation.NativeAccelerationJets Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open NativeStress NativeStress.ElectedRows NativeStress.ElectedRows.PacketColumns
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise TensorProduct Bundle MeasureTheory

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2400000

open Installation.FiniteStageMetricBudget
open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
private local instance compactAngleTerminal : CompactSpace Real.Angle := by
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

section FrozenPositiveJetPrices
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance 2300] spectralMapNorm spectralMapSeminorm spectralMapSpace spectralMapOpNorm
attribute [local instance 2400] spectralDualSeminorm spectralFormNorm spectralFormSeminorm spectralFormSpace spectralInsertionNorm

open Set Module Function Filter Bundle Manifold Matrix MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open Endpoint Convergence Convergence.Smoothing NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference Installation
open Installation.NativeAccelerationJets Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open NativeStress NativeStress.ElectedRows NativeStress.ElectedRows.PacketColumns
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise TensorProduct Bundle MeasureTheory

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

end FrozenPositiveJetPrices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.PriceLemmas
