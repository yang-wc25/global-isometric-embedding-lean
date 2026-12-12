import CriticalEmbedding.Coefficients.NativeOriginalInstalledCorrection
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

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Fintype ι] [DecidableEq ι]
local notation "D" => X×ℝ
local notation "Cols" => Matrix ι (Fin 2) ℂ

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
    (near : ∀ᶠ y in 𝓝 (c,t₀),good y ∧ neg y<0 ∧ ContDiffAt ℝ ∞ neg y ∧
      ContDiffAt ℝ ∞ (fun v => pos v/|neg v|) y) :
    OriginalMaterialTimeWindow pos neg good c L t₀ R q := by
  let ratio (y : D) := pos y/|neg y|
  let center : D := (c,t₀)
  have at₀ := near.self_of_nhds
  have floor₀ : σ≤deriv (fun s => ratio (c,s)) t₀ := by
    change σ≤deriv (fun s => pos (c,s)/|neg (c,s)|) t₀
    rw [germ.deriv_eq]
    exact floor _ ⟨ltime.le,rtime.le⟩
  have hd := eventually_partial_deriv_gt_half ratio c t₀ (at₀.2.2.2.of_le (by norm_num))
    (slope.trans_le floor₀)
  have common := near.and (hd.mono fun y hy => (div_le_div_of_nonneg_right floor₀ (by norm_num : (0:ℝ)≤2)).trans_lt hy)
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
    (P F : D → Cols) (s : ℝ → ℂ) (H₀ : ℝ → Matrix ι ι ℂ) (c : X) (t₀ : ℝ)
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
    ∃ (θ : D → ℂ) (H : D → Matrix ι ι ℂ),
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

set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.InstalledEntry

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) firstStartFormNorm0 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))
open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Installation.PolarGap

private local instance compactAngle0 : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

section
open Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar

private theorem referencedStartAmplitude {k : ℕ} {t : Fin (k+1) → ℝ} {τ a : ℝ}
    (hτ : τ ∈ Ioc (0:ℝ) 1) (ht : ∀ i, t i ∈ Ioc (0:ℝ) 1) (ha : 0 < a) :
    let x := min a 1 / 2
    x ∈ Ioo (0:ℝ) a ∧ x * Installation.FiniteStageMetricBudget.totalRatio τ t ∈ Ioc (0:ℝ) 1 := by
  intro x
  have hmin : 0 < min a (1:ℝ) := lt_min ha zero_lt_one
  have hx : 0 < x := half_pos hmin
  have small : x ≤ 1 := (half_lt_self hmin).le.trans (min_le_right _ _)
  have ratio : Installation.FiniteStageMetricBudget.totalRatio τ t ∈ Ioc (0:ℝ) 1 := by
    unfold Installation.FiniteStageMetricBudget.totalRatio
    exact ⟨mul_pos hτ.1 (Finset.prod_pos fun i _ => (ht i).1),
      (mul_le_of_le_one_right hτ.1.le
        (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans hτ.2⟩
  exact ⟨⟨hx,(half_lt_self hmin).trans_le (min_le_left _ _)⟩,mul_pos hx ratio.1,
    (mul_le_of_le_one_right hx.le ratio.2).trans small⟩

end

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open scoped Manifold

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (le_of_lt (And.left (And.right (materialPulseInterval 4))))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → (ReferenceAmbient n)) (χ : (RetainedSite n («D».beforePulse+1)) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → (ReferenceAmbient n))
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (B : M×ℝ → (FourColumnFamily n (ReferenceAmbient n)))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ))

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh B spray q}
variable (rawSmooth : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j))
  (core : (RetainedSite n («D».beforePulse+1)) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
local notation "ψ" => originalPaidCopyWeight core copies

open Convergence Convergence.Smoothing
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M} (blocks : PhysicalTransferBlocks atlas)
local notation "bCount" => «D».beforePulse
local notation "ord" t:arg => (fun i : Fin «D».beforePulse => Installation.FiniteStageMetricBudget.prefixRatio t (Fin.castSucc i))
local notation "pulseR" t:arg => Installation.FiniteStageMetricBudget.prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => Installation.FiniteStageMetricBudget.totalRatio τ t
local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held

local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

private local instance (priority := 2100) firstStartRiemannianTangentNorm0
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [h : Bundle.RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology (h.g.continuousAt x) (h.g.isVonNBounded x)

local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "criticalF" u:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
variable (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j) («guard» : ℝ) (hg : 0<«guard»)
private abbrev referencedOrder (b₀ : PhysicalTransferBlocks atlas) : ℕ :=
  (b₀.block 0).grade
variable (U : PrefixChartCollars atlas «D».beforePulse)

local notation "entry" => installedQuarticAmplitude atlas blocks analytic «guard» hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα «guard» hg
local notation "grade" => (blocks.block 0).grade
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entry (entrySpec).1 (entrySpec).2.1
/-- The original chart tensor, the initial state of block zero and the
vertical margins of the very same smooth closed embedding. -/
def EmbeddedMetricStart (height₀ : M → CriticalEmbedding.E Q) (cb₀ db₀ : ℝ)
    (last : M → Target) (r₀ : Installation.FiniteInstallationFamily.Scale) (slope₀ : ℝ) : Prop :=
  ContMDiff IM 𝓘(ℝ,Target) ∞ last ∧ Topology.IsClosedEmbedding last ∧
  (letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
   Draft.heightMargins (criticalHeightReadout n h₇ ∘ last)
     (fun x y : M => (riemannianEDist IM x y).toReal) (cb₀/2) (db₀/2)) ∧
  (∃ I : FiniteInstallationTo g height₀ (criticalHeightReadout n h₇) last (cb₀/2) (db₀/4),2≤I.K) ∧
  ∀ centers : «ι» → Model,∃ narrow : (r₀:ℝ)≤1,
    (∀ i y,y∈atlas.observationSet centers r₀ i → ∀ j≤grade,
      ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((r₀:ℝ)*slope₀) last
        (atlas.nativeCharts centers r₀ i)) y‖≤entry) ∧
    BlockEntrance (PhysicalIterationStandard atlas centers r₀ narrow blocks.block g last ((r₀:ℝ)*slope₀))
      PhysicalIterationState.amplitude (PhysicalIterationState.low atlas centers r₀) 0
      (finiteExitCap atlas blocks analytic «guard» hg) «guard» 0 start₀ ∧
    CurrentPhysicalEllipticity g last ∧ (start₀).low atlas centers r₀=0 ∧ ‖(start₀).low atlas centers r₀‖<«guard»

local notation "StartAt" F:arg r:arg μ:arg =>
  EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
    («guard»:=«guard») (hg:=hg) (fun x => s • height x) cb db F r μ

section
open Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar

private theorem referencedTransportHeight {w₀ w₁ : M → CriticalEmbedding.E Q}
    {last : M → Target} {c₀ d₀ : ℝ} {steps₀ : ℕ} (same : w₀ = w₁)
    (installed : FiniteInstallationTo g w₀ (criticalHeightReadout n h₇) last c₀ d₀)
    (len : installed.K = steps₀+2) :
    ∃ I : FiniteInstallationTo g w₁ (criticalHeightReadout n h₇) last c₀ d₀, 2 ≤ I.K := by
  subst w₁
  exact ⟨installed,by rw [len]; exact Nat.le_add_left 2 steps₀⟩

end

/-- The stored prefix and terminal maps in the priced history already
supply the immersed and separated representative of the metric class. -/
theorem OriginalCorrectionReferenceHistory.embedded_reference_start {held τ : ℝ} {t : Fin (bCount+1) → ℝ}
    {A fee η : ℝ} {u : M → Amb}
    {pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family (n := n) A) A fee η u}
    (hist : OriginalCorrectionReferenceHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic) (hα:=hα) («guard»:=«guard») (hg:=hg)
      U held τ t A fee η u pl)
    (gradePaid : 2≤referencedOrder blocks) (bound : ℝ) (positive : 0<bound) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
    ∃ (last : M → Target) (r₀ : Installation.FiniteInstallationFamily.Scale),(r₀:ℝ)≤bound ∧ StartAt last r₀ (A*(termR τ t)) ∧
      ∀ centers : «ι» → Model,NativeReferenceSecondThird atlas centers r₀ (1/2) last := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  refine fun hd => ?_
  obtain ⟨base,within,small,rawTable,width,p,e,paid,doors,metric,geometry,reference⟩ := hist bound positive
  obtain ⟨smooth,⟨installed,len,maps,steps⟩,heightAt⟩ := geometry
  obtain ⟨margin,closed⟩ := heightAt hd
  have exactHeight : criticalHeightReadout n h₇ ∘ (criticalF u)=(fun x => s • height x) :=
    funext (criticalHeightReadout_graph h₇ u height s)
  refine ⟨_,e,paid.terminal_below_base.trans within,?_,reference gradePaid⟩
  have installedBound := referencedTransportHeight (g:=g) (h₇:=h₇) (steps₀:=bCount) exactHeight installed len
  exact ⟨smooth,closed,margin,installedBound,metric⟩

/-- All requested absolute bounds are imposed after the initial
amplitude and graph have been selected. -/
def ReferencedBlockStarts {ι₀ : Type*} [Fintype ι₀] {atlas₀ : BufferedScalarAtlas ι₀ n M}
    (B₀ : PhysicalTransferBlocks atlas₀) (g' : Draft.Metric n M)
    (h : 7≤n) (height₀ : M → CriticalEmbedding.E Q) (cb₀ db₀ : ℝ) : Prop :=
  ∀ cap>(0:ℝ), WeightMetricAllowance g' atlas₀ cap →
    ∀ (request : ℕ → ℝ), (∀ j,0<request j) → ∀ (room : ℝ) (positive : 0<room),
      let allow := weightInitialAllowance request cap
      ∃ hp : ∀ j,0<allow j,∀ bound>(0:ℝ),∃ (F : M → Target) (r : Installation.FiniteInstallationFamily.Scale) (μ : ℝ),
        (r:ℝ)≤bound ∧ 0<μ ∧ μ≤1 ∧
        EmbeddedMetricStart (g:=g') (h₇:=h) (blocks:=B₀) (analytic:=allow) (hα:=hp)
          («guard»:=room) (hg:=positive) height₀ cb₀ db₀ F r μ ∧
        ∀ centers : ι₀ → CriticalEmbedding.E n,NativeReferenceSecondThird atlas₀ centers r (1/2) F

private theorem referenceSmoothHeight {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {height : M → V} {s : ℝ}
    (smooth : ContMDiff IM 𝓘(ℝ,V) ∞ (fun x => s • height x))
    (separates : Injective (fun x => s • height x)) :
    ContMDiff IM 𝓘(ℝ,V) ∞ height := by
  by_cases hs : s = 0
  · intro x
    have eq : height = fun _ : M => height x := by
      funext y
      exact congrArg height (show y = x from separates (by simp [hs]))
    rw [eq]
    exact (show ContMDiff IM 𝓘(ℝ,V) ∞ (fun _ : M => height x) from contMDiff_const) x
  · let L := s⁻¹ • ContinuousLinearMap.id ℝ V
    have back : L ∘ (fun x => s • height x) = height := by
      funext x
      change s⁻¹ • (s • height x) = height x
      rw [smul_smul,inv_mul_cancel₀ hs,one_smul]
    exact back ▸ (L.contMDiff.comp smooth)


include seed spray q rawSmooth in
private theorem elect_referenced_block_starts_at (gradePaid : 2≤referencedOrder blocks)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    ReferencedBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  classical
  have hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height := by
    obtain ⟨K,A₀,c,_,ha,_,_,buy⟩ := (prices (fun _ => 1) 1 1 1 zero_lt_one).2
    obtain ⟨u,_,_,_,_,_,_,smooth,_,_,margin,_⟩ :=
      buy (A₀/2) ⟨half_pos ha,half_lt_self ha⟩ 1 zero_lt_one
    have read : criticalHeightReadout n h₇ ∘ (criticalF u) = (fun x => s • height x) :=
      funext (criticalHeightReadout_graph h₇ u height s)
    apply referenceSmoothHeight (s:=s)
    · rw [← read]
      exact (criticalHeightReadout n h₇).contMDiff.comp smooth
    · rw [← read]
      exact CriticalEmbedding.Reference.injective_of_heightMargins margin
  intro mc hm geom request req room positive allow
  have hp := weightInitialAllowance_pos req hm
  obtain ⟨collar,minimum,one,stages⟩ := elect_original_installed_correction_with_reference
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=blocks) (analytic:=allow) (hα:=hp) («guard»:=room) (hg:=positive)
    href imm (fun i => (inner i).1) (fun i => (inner i).2) hsf hds hd outer layer (@firsts)
    hn hz solved prices mc geom (min_le_right _ _)
  obtain ⟨τ,hτ,t,ht,amax,hmax,fee,hfee,buy⟩ := stages minimum le_rfl
  let A := (min amax 1)/2
  have bounds := referencedStartAmplitude hτ ht hmax
  have hA : A ∈ Ioo (0:ℝ) amax := bounds.1
  obtain ⟨η,hη,u,pl,history⟩ := buy A hA
  refine ⟨hp,?_⟩
  intro bound hb
  obtain ⟨F,r,inBound,installed,refs⟩ := OriginalCorrectionReferenceHistory.embedded_reference_start
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=allow) (hα:=hp)
    («guard»:=room) (hg:=positive) (U:=collar) (held:=minimum) (τ:=τ) (t:=t)
    (A:=A) (fee:=fee) (η:=η) (u:=u) (pl:=pl) history gradePaid bound hb hdist
  exact ⟨F,r,A*(termR τ t),inBound,bounds.2.1,bounds.2.2,installed,refs⟩

#print axioms OriginalCorrectionReferenceHistory.embedded_reference_start
#print axioms ReferencedBlockStarts

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.InstalledEntry

set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.InstalledEntry

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) firstStartFormNorm1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))
open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Installation.PolarGap

private local instance compactAngle1 : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

section
open Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar

private theorem firstTableStartAmplitude {k : ℕ} {t : Fin (k+1) → ℝ} {τ a : ℝ}
    (hτ : τ ∈ Ioc (0:ℝ) 1) (ht : ∀ i, t i ∈ Ioc (0:ℝ) 1) (ha : 0 < a) :
    let x := min a 1 / 2
    x ∈ Ioo (0:ℝ) a ∧ x * Installation.FiniteStageMetricBudget.totalRatio τ t ∈ Ioc (0:ℝ) 1 := by
  intro x
  have hmin : 0 < min a (1:ℝ) := lt_min ha zero_lt_one
  have hx : 0 < x := half_pos hmin
  have small : x ≤ 1 := (half_lt_self hmin).le.trans (min_le_right _ _)
  have ratio : Installation.FiniteStageMetricBudget.totalRatio τ t ∈ Ioc (0:ℝ) 1 := by
    unfold Installation.FiniteStageMetricBudget.totalRatio
    exact ⟨mul_pos hτ.1 (Finset.prod_pos fun i _ => (ht i).1),
      (mul_le_of_le_one_right hτ.1.le
        (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans hτ.2⟩
  exact ⟨⟨hx,(half_lt_self hmin).trans_le (min_le_left _ _)⟩,mul_pos hx ratio.1,
    (mul_le_of_le_one_right hx.le ratio.2).trans small⟩

end

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open scoped Manifold

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (le_of_lt (And.left (And.right (materialPulseInterval 4))))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → (ReferenceAmbient n)) (χ : (RetainedSite n («D».beforePulse+1)) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → (ReferenceAmbient n))
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (B : M×ℝ → (FourColumnFamily n (ReferenceAmbient n)))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ))

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh B spray q}
variable (rawSmooth : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j))
  (core : (RetainedSite n («D».beforePulse+1)) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)
local notation "ψ" => originalPaidCopyWeight core copies

open Convergence Convergence.Smoothing
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M} (blocks : PhysicalTransferBlocks atlas)
local notation "bCount" => «D».beforePulse
local notation "ord" t:arg => (fun i : Fin «D».beforePulse => Installation.FiniteStageMetricBudget.prefixRatio t (Fin.castSucc i))
local notation "pulseR" t:arg => Installation.FiniteStageMetricBudget.prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => Installation.FiniteStageMetricBudget.totalRatio τ t
local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ord t) (pulseR t) (termR τ t) held

local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

private local instance (priority := 2100) firstStartRiemannianTangentNorm1
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [h : Bundle.RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology (h.g.continuousAt x) (h.g.isVonNBounded x)

local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "criticalF" u:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
variable (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j) («guard» : ℝ) (hg : 0<«guard»)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic «guard» hg
variable (U : PrefixChartCollars atlas «D».beforePulse)



local notation "StartAt" F:arg r:arg μ:arg =>
  EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=blocks) (analytic:=analytic) (hα:=hα)
    («guard»:=«guard») (hg:=hg) (fun x => s • height x) cb db F r μ

section
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

section
open Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar

private theorem firstTableTransportHeight {w₀ w₁ : M → CriticalEmbedding.E Q}
    {last : M → Target} {c₀ d₀ : ℝ} {steps₀ : ℕ} (same : w₀ = w₁)
    (installed : FiniteInstallationTo g w₀ (criticalHeightReadout n h₇) last c₀ d₀)
    (len : installed.K = steps₀+2) :
    ∃ I : FiniteInstallationTo g w₁ (criticalHeightReadout n h₇) last c₀ d₀, 2 ≤ I.K := by
  subst w₁
  exact ⟨installed,by rw [len]; exact Nat.le_add_left 2 steps₀⟩

end

/-- The stored prefix and terminal maps in the priced history already
supply the immersed and separated representative of the metric class. -/
theorem OriginalCorrectionFirstTableHistory.embedded_first_table {held τ : ℝ} {t : Fin (bCount+1) → ℝ}
    {A fee η : ℝ} {u : M → Amb}
    {pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family (n := n) A) A fee η u}
    (hist : OriginalCorrectionFirstTableHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=analytic) (hα:=hα) («guard»:=«guard») (hg:=hg)
      U held τ t A fee η u pl)
    (bound : ℝ) (positive : 0<bound) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
    ∃ (last : M → Target) (r₀ : Installation.FiniteInstallationFamily.Scale),(r₀:ℝ)≤bound ∧ StartAt last r₀ (A*(termR τ t)) ∧
      ∀ centers : «ι» → Model,NativeReferenceSecondThird atlas centers r₀ (1/2) last ∧
        ∀ i j,2≤j → j≤(blocks.block 1).grade → ∀ y∈atlas.observationSet centers r₀ i,
          (entry^(blocks.block 0).ε)^(j-1)*‖iteratedFDeriv ℝ j
            (fderiv ℝ (nativeReferenceMap atlas centers r₀ last i)) y‖≤1/2 := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  refine fun hd => ?_
  obtain ⟨base,within,small,rawTable,width,p,e,paid,doors,metric,geometry,reference⟩ := hist bound positive
  obtain ⟨smooth,⟨installed,len,maps,steps⟩,heightAt⟩ := geometry
  obtain ⟨margin,closed⟩ := heightAt hd
  have exactHeight : criticalHeightReadout n h₇ ∘ (criticalF u)=(fun x => s • height x) :=
    funext (criticalHeightReadout_graph h₇ u height s)
  refine ⟨_,e,paid.terminal_below_base.trans within,?_,reference⟩
  have installedBound := firstTableTransportHeight (g:=g) (h₇:=h₇) (steps₀:=bCount) exactHeight installed len
  exact ⟨smooth,closed,margin,installedBound,metric⟩

/-- All requested absolute bounds are imposed after the initial
amplitude and graph have been selected. -/
def FirstTableBlockStarts {ι₀ : Type*} [Fintype ι₀] {atlas₀ : BufferedScalarAtlas ι₀ n M}
    (B₀ : PhysicalTransferBlocks atlas₀) (g' : Draft.Metric n M)
    (h : 7≤n) (height₀ : M → CriticalEmbedding.E Q) (cb₀ db₀ : ℝ) : Prop :=
  ∀ cap>(0:ℝ), WeightMetricAllowance g' atlas₀ cap →
    ∀ (request : ℕ → ℝ), (∀ j,0<request j) → ∀ (room : ℝ) (positive : 0<room),
      let allow := weightInitialAllowance request cap
      ∃ hp : ∀ j,0<allow j,∀ bound>(0:ℝ),∃ (F : M → Target) (r : Installation.FiniteInstallationFamily.Scale) (μ : ℝ),
        (r:ℝ)≤bound ∧ 0<μ ∧ μ≤1 ∧
        EmbeddedMetricStart (g:=g') (h₇:=h) (blocks:=B₀) (analytic:=allow) (hα:=hp)
          («guard»:=room) (hg:=positive) height₀ cb₀ db₀ F r μ ∧
        ∀ centers : ι₀ → CriticalEmbedding.E n,NativeReferenceSecondThird atlas₀ centers r (1/2) F ∧
          ∀ i j,2≤j → j≤(B₀.block 1).grade → ∀ y∈atlas₀.observationSet centers r i,
            ((installedQuarticAmplitude atlas₀ B₀ allow room positive)^(B₀.block 0).ε)^(j-1)*
              ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas₀ centers r F i)) y‖≤1/2

end

private theorem firstTableSmoothHeight {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {height : M → V} {s : ℝ}
    (smooth : ContMDiff IM 𝓘(ℝ,V) ∞ (fun x => s • height x))
    (separates : Injective (fun x => s • height x)) :
    ContMDiff IM 𝓘(ℝ,V) ∞ height := by
  by_cases hs : s = 0
  · intro x
    have eq : height = fun _ : M => height x := by
      funext y
      exact congrArg height (show y = x from separates (by simp [hs]))
    rw [eq]
    exact (show ContMDiff IM 𝓘(ℝ,V) ∞ (fun _ : M => height x) from contMDiff_const) x
  · let L := s⁻¹ • ContinuousLinearMap.id ℝ V
    have back : L ∘ (fun x => s • height x) = height := by
      funext x
      change s⁻¹ • (s • height x) = height x
      rw [smul_smul,inv_mul_cancel₀ hs,one_smul]
    exact back ▸ (L.contMDiff.comp smooth)


include seed spray q rawSmooth in
private theorem elect_first_table_block_starts_at
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (inner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
      dist=(fun x y : M => (riemannianEDist IM x y).toReal)) :
    FirstTableBlockStarts blocks g h₇ (fun x => s • height x) cb db := by
  classical
  have hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height := by
    obtain ⟨K,A₀,c,_,ha,_,_,buy⟩ := (prices (fun _ => 1) 1 1 1 zero_lt_one).2
    obtain ⟨u,_,_,_,_,_,_,smooth,_,_,margin,_⟩ :=
      buy (A₀/2) ⟨half_pos ha,half_lt_self ha⟩ 1 zero_lt_one
    have read : criticalHeightReadout n h₇ ∘ (criticalF u) = (fun x => s • height x) :=
      funext (criticalHeightReadout_graph h₇ u height s)
    apply firstTableSmoothHeight (s:=s)
    · rw [← read]
      exact (criticalHeightReadout n h₇).contMDiff.comp smooth
    · rw [← read]
      exact CriticalEmbedding.Reference.injective_of_heightMargins margin
  intro mc hm geom request req room positive allow
  have hp := weightInitialAllowance_pos req hm
  obtain ⟨collar,minimum,one,stages⟩ := elect_original_installed_first_table
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (blocks:=blocks) (analytic:=allow) (hα:=hp) («guard»:=room) (hg:=positive)
    href imm (fun i => (inner i).1) (fun i => (inner i).2) hsf hds hd outer layer (@firsts)
    hn hz solved prices mc geom (min_le_right _ _)
  obtain ⟨τ,hτ,t,ht,amax,hmax,fee,hfee,buy⟩ := stages minimum le_rfl
  let A := (min amax 1)/2
  have bounds := firstTableStartAmplitude hτ ht hmax
  have hA : A ∈ Ioo (0:ℝ) amax := bounds.1
  obtain ⟨η,hη,u,pl,history⟩ := buy A hA
  refine ⟨hp,?_⟩
  intro bound hb
  obtain ⟨F,r,inBound,installed,refs⟩ := OriginalCorrectionFirstTableHistory.embedded_first_table
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (blocks:=blocks) (analytic:=allow) (hα:=hp)
    («guard»:=room) (hg:=positive) (U:=collar) (held:=minimum) (τ:=τ) (t:=t)
    (A:=A) (fee:=fee) (η:=η) (u:=u) (pl:=pl) history bound hb hdist
  exact ⟨F,r,A*(termR τ t),inBound,bounds.2.1,bounds.2.2,installed,refs⟩

#print axioms OriginalCorrectionFirstTableHistory.embedded_first_table
#print axioms FirstTableBlockStarts

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.InstalledEntry
