import CriticalEmbedding.Coefficients.MixedRootTranslation
import CriticalEmbedding.Coefficients.OriginalPrimitiveFrames
import CriticalEmbedding.Coefficients.NativeProbeRetraction

/-! Coordinate invariance of the vertical derivative of the true kernel incidence. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter MeasureTheory Matrix Bundle Manifold Stress GlobalEmbedding.Paper CriticalEmbedding.Phase1 Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
open GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open NativeStress
open scoped Topology ContDiff InnerProductSpace BigOperators Classical AtlasParameterInstances TensorProduct Bundle

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _
private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

/-- The coordinates of any differentiable curve in a smooth moving subspace
are differentiable. A Gram left inverse only uses the fixed ambient metric. -/
theorem differentiable_frame_curve_coordinates {e : ℕ} {V Z : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (fr : Fin e → Z → V)
    {U : Set Z} (ho : IsOpen U) (smooth : ∀ i,ContDiffOn ℝ ∞ (fr i) U)
    (indep : ∀ y∈U,LinearIndependent ℝ (fun i => fr i y))
    (path : ℝ → Z) (hp : DifferentiableAt ℝ path 0) (hu : path 0∈U)
    (q : ℝ → V) (hq : DifferentiableAt ℝ q 0)
    (mem : ∀ᶠ t in 𝓝 (0:ℝ),q t ∈ Submodule.span ℝ (range fun i => fr i (path t))) :
    ∃ c : ℝ → Fin e → ℝ,DifferentiableAt ℝ c 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), (∑ i,c t i • fr i (path t))=q t := by
  let B (y : Z) := finiteFrameOperator (fun i => fr i y)
  let J : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let c (t : ℝ) := ProbeRetraction.retract J (B (path t)) (q t)
  have posJ (u : V) (hn : u≠0) : 0<J u u := real_inner_self_pos.mpr hn
  have hr := ProbeRetraction.retract_smoothAt J posJ B (path 0)
    ((finiteFrameOperator_smooth fr smooth).contDiffAt (ho.mem_nhds hu)) (finiteFrameOperator_injective (indep _ hu))
  refine ⟨c,((hr.differentiableAt (by simp)).comp 0 hp).clm_apply hq,?_⟩
  filter_upwards [hp.continuousAt (ho.mem_nhds hu),mem] with t ht hm
  rw [← finiteFrameOperator_range] at hm
  obtain ⟨w,hw⟩ := hm
  change B (path t) w=q t at hw
  rw [← finiteFrameOperator_apply]
  change B (path t) (ProbeRetraction.retract J (B (path t)) (q t))=q t
  rw [← hw,ProbeRetraction.retract_left J posJ _ (finiteFrameOperator_injective (indep _ ht))]

private theorem dualEntries_evaluate (e : ℕ) (L : Module.Dual ℝ (Fin e → ℝ)) (w : Fin e → ℝ) :
    ∑ j,w j * dualEntries e L j=L w := by
  have split : (∑ j,w j • Pi.single j (1:ℝ))=w := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _=L (∑ j,w j • Pi.single j 1) := by simp only [map_sum,map_smul,smul_eq_mul,dualEntries_apply]
    _=L w := congrArg L split

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}
local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore Iₘ M)
local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Frm" => (Fin (2*n-1) → ℝ)
local notation "Host" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" => normalSpace (I := Iₘ) f
private local instance originalNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance originalSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

private local instance rootDirectionFramesCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

variable (x : M) (pulse : Icc lo hi)

open NativeStress

/-- A zero derivative of the coordinates in one genuine local kernel frame
gives the intrinsic derivative on every differentiable held curve. The
root equation cancels the derivative of the curve's frame coefficients. -/
theorem heldRootDirection.of_frame_zero {a : NormalCoefficientParameters n} {u du : Ang×Nrm x}
    (root : fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a u)
    (U : Set Host) (ho : IsOpen U) (fr : Fin (2*n-1) → Host → StressCoordinateModel n)
    (hs : ∀ i,ContDiffOn ℝ ∞ (fr i) U) (hy : (extChartAt Iₘ x x,u.1,pulse.val)∈U)
    (ker : ∀ y∈U,LinearIndependent ℝ (fun i => fr i y) ∧
      Submodule.span ℝ (range fun i => fr i y)=(nativeIntegerHeldChart (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code) b x D raw z m ρ θ d ds δ C ε y).ker)
    (hr : ∀ i,ContDiffOn ℝ ∞ (frameOptionalRow (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin) D raw z sf ds b x fr i) U)
    (hzero : let y : Host := (extChartAt Iₘ x x,u.1,pulse.val)
      let R : OldLine n → Host → Frm →L[ℝ] ℝ := frameOptionalRow (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin) D raw z sf ds b x fr
      mixedMarkProfile seed x z.oldRows a (fun i => (R i y).toLinearMap)
        (fun i => (fderiv ℝ (R i) y (0,du.1,0)).toLinearMap)
        u.2 du.2 (fun j => (u.1 j : Real.Angle)) du.1=0) :
    heldRootDirection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a u du := by
  let y : Host := (extChartAt Iₘ x x,u.1,pulse.val)
  let line := kernelFrameAngleLine y du.1
  let ζ : Fin (n/20) → Real.Angle := fun j => (u.1 j : Real.Angle)
  let R : OldLine n → Host → Frm →L[ℝ] ℝ := frameOptionalRow (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin) D raw z sf ds b x fr
  let row (t : ℝ) (i : OldLine n) : Module.Dual ℝ Frm := (R i (line t)).toLinearMap
  let rd (i : OldLine n) : Module.Dual ℝ Frm := (fderiv ℝ (R i) y (0,du.1,0)).toLinearMap
  let S (t : ℝ) : Frm := fixedMarkProfile seed x a (row t) (u.2+t•du.2) (integerEnergyValue z.oldRows (torusLine ζ du.1 t))
  have h0 : line 0=y := kernelFrameAngleLine_zero _ _
  have dline : HasDerivAt line (0,du.1,0) 0 := by
    simpa only [line,kernelFrameAngleLine,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (0,du.1,0 : Host)).const_add y
  have near : ∀ᶠ t in 𝓝 (0:ℝ),line t∈U := dline.continuousAt (by rw [h0]; exact ho.mem_nhds hy)
  have base : S 0=0 := by
    simpa only [S,row,h0,zero_smul,add_zero,torusLine_zero] using fixedSlowRoot.frame_zero (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds b
      lo hi ε δ C x pulse a u.1 u.2 fr (ker y hy).2 root
  have ray : HasDerivAt S 0 0 := by
    have ds₀ := fixedMarkProfile_mark_derivative seed x z.oldRows a row rd u.2 du.2 ζ du.1
      (kernelFrameAngleLine_optional_derivative ho y hy du.1 R hr)
    have zero : mixedMarkProfile seed x z.oldRows a (row 0) rd u.2 du.2 ζ du.1=0 := by
      simpa only [row,h0] using hzero
    rw [zero] at ds₀
    exact ds₀
  intro q dq hk
  have mem : ∀ᶠ t in 𝓝 (0:ℝ),q t ∈ Submodule.span ℝ (range fun i => fr i (line t)) := by
    filter_upwards [near,hk] with t ht hm
    rw [(ker _ ht).2]
    exact hm
  obtain ⟨c,dc,synth⟩ := differentiable_frame_curve_coordinates fr ho hs (fun v hv => (ker v hv).1) line
    dline.differentiableAt (by rw [h0]; exact hy) q dq mem
  have dsj (j : Fin (2*n-1)) := hasDerivAt_pi.mp ray j
  have dcj (j : Fin (2*n-1)) := hasDerivAt_pi.mp dc.hasDerivAt j
  have product : HasDerivAt (fun t => ∑ j,c t j*S t j) 0 0 := by
    simpa only [base,Pi.zero_apply,mul_zero,add_zero,Finset.sum_const_zero] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (dcj j).mul (dsj j))
  apply HasDerivAt.deriv
  apply product.congr_of_eventuallyEq
  filter_upwards [synth] with t ht
  let L : Module.Dual ℝ Frm := scalarIncidenceVariation (row t) (u.2+t•du.2) (integerEnergyValue z.oldRows (torusLine ζ du.1 t))
    (fun i => seed.parameterNormal x (a i))
  change (∑ i,chartOptionalRow (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin) D raw z sf ds b x i (line t) (q t) * _) = ∑ j,c t j*dualEntries _ L j
  rw [dualEntries_evaluate,← ht]
  simp only [L,scalarIncidenceVariation_apply,row,R,frameOptionalRow,rowInFrame_apply]

/-- The local smooth marked section whose derivative appears in the normal
quotient of the discriminant. The real lifts cover the original angle torus. -/
def markedFrameSection (a : NormalCoefficientParameters n) (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (u : Ang×Nrm x) : Frm :=
  let y : Host := (extChartAt Iₘ x x,u.1,pulse.val)
  fixedMarkProfile seed x a (fun i => (frameOptionalRow (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin) D raw z sf ds b x fr i y).toLinearMap)
    u.2 (integerEnergyValue z.oldRows (fun j => (u.1 j : Real.Angle)))

theorem markedFrameSection_fderiv (a : NormalCoefficientParameters n) (u du : Ang×Nrm x)
    (U : Set Host) (ho : IsOpen U) (fr : Fin (2*n-1) → Host → StressCoordinateModel n)
    (hy : (extChartAt Iₘ x x,u.1,pulse.val)∈U) (hr : ∀ i,ContDiffOn ℝ ∞ (frameOptionalRow (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin) D raw z sf ds b x fr i) U) :
    let y : Host := (extChartAt Iₘ x x,u.1,pulse.val)
    let R : OldLine n → Host → Frm →L[ℝ] ℝ := frameOptionalRow (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin) D raw z sf ds b x fr
    fderiv ℝ (markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) seed D raw z sf ds b lo hi x pulse a fr) u du =
      mixedMarkProfile seed x z.oldRows a (fun i => (R i y).toLinearMap) (fun i => (fderiv ℝ (R i) y (0,du.1,0)).toLinearMap)
        u.2 du.2 (fun j => (u.1 j : Real.Angle)) du.1 := by
  intro y R
  let mark (v : Ang×Nrm x) : Host := (extChartAt Iₘ x x,v.1,pulse.val)
  let S := markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) seed D raw z sf ds b lo hi x pulse a fr
  let O := mark ⁻¹' U
  have hs : ContDiff ℝ ∞ mark := contDiff_const.prodMk (contDiff_fst.prodMk contDiff_const)
  have op : IsOpen O := ho.preimage hs.continuous
  have hS : ContDiffOn ℝ ∞ S O :=
    fixedMarkProfile_smooth seed x contDiffOn_const contDiff_snd.contDiffOn
      (fun i => ((integerEnergyValue_lift_smooth z.oldRows i).comp contDiff_fst).contDiffOn)
      (fun i => (hr i).comp hs.contDiffOn (fun _ h => h))
  let line (t : ℝ) := u+t•du
  have dl : HasDerivAt line du 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const du).const_add u
  have dS : HasFDerivAt S (fderiv ℝ S u) (line 0) := by
    simpa only [line,zero_smul,add_zero] using ((hS.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  let row (t : ℝ) (i : OldLine n) : Module.Dual ℝ Frm := (R i (kernelFrameAngleLine y du.1 t)).toLinearMap
  let dot (i : OldLine n) : Module.Dual ℝ Frm := (fderiv ℝ (R i) y (0,du.1,0)).toLinearMap
  let ζ : Fin (n/20) → Real.Angle := fun j => (u.1 j : Real.Angle)
  have h := fixedMarkProfile_mark_derivative seed x z.oldRows a row dot u.2 du.2 ζ du.1
    (kernelFrameAngleLine_optional_derivative ho y hy du.1 R hr)
  have eq (t : ℝ) : S (line t)=fixedMarkProfile seed x a (row t) (u.2+t•du.2) (integerEnergyValue z.oldRows (torusLine ζ du.1 t)) := by
    have pt : mark (line t)=kernelFrameAngleLine y du.1 t := by
      apply Prod.ext (by simp [mark,kernelFrameAngleLine,y])
      apply Prod.ext rfl (by simp [mark,kernelFrameAngleLine,y])
    have angle : (fun j => ((line t).1 j : Real.Angle))=torusLine ζ du.1 t :=
      funext fun j => Real.Angle.coe_add _ _
    change fixedMarkProfile seed x a (fun i => (R i (mark (line t))).toLinearMap) (line t).2 _=_
    rw [pt,angle]
  have ray := (dS.comp_hasDerivAt 0 dl).unique (h.congr_of_eventuallyEq (Filter.Eventually.of_forall eq))
  simpa only [row,kernelFrameAngleLine_zero] using ray

theorem heldRootDirection_iff_markedFrameSection_fderiv {a : NormalCoefficientParameters n} {u du : Ang×Nrm x}
    (root : fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a u)
    (U : Set Host) (ho : IsOpen U) (fr : Fin (2*n-1) → Host → StressCoordinateModel n)
    (hs : ∀ i,ContDiffOn ℝ ∞ (fr i) U) (hy : (extChartAt Iₘ x x,u.1,pulse.val)∈U)
    (ker : ∀ y∈U,LinearIndependent ℝ (fun i => fr i y) ∧
      Submodule.span ℝ (range fun i => fr i y)=(nativeIntegerHeldChart (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code) b x D raw z m ρ θ d ds δ C ε y).ker)
    (hr : ∀ i,ContDiffOn ℝ ∞ (frameOptionalRow (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin) D raw z sf ds b x fr i) U) :
    heldRootDirection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a u du ↔
      fderiv ℝ (markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) seed D raw z sf ds b lo hi x pulse a fr) u du=0 := by
  rw [markedFrameSection_fderiv (n := n) (M := M) (pos := pos) (Nmin := Nmin) seed D raw z sf ds b lo hi x pulse a u du U ho fr hy hr]
  exact ⟨fun h => heldRootDirection.frame_zero (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse h U ho fr hs hy
    (fun p hp => (ker p hp).2) hr,
    fun h => heldRootDirection.of_frame_zero (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse root U ho fr hs hy ker hr h⟩

#print axioms differentiable_frame_curve_coordinates
#print axioms heldRootDirection.of_frame_zero
#print axioms markedFrameSection_fderiv
#print axioms heldRootDirection_iff_markedFrameSection_fderiv
end CriticalEmbedding.Coefficients.FlagStarRows

