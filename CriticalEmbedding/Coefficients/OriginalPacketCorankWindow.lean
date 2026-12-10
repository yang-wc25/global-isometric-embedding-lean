import CriticalEmbedding.Coefficients.OriginalPacketCorankElection
import CriticalEmbedding.Coefficients.Continuation.CompactChartBuffers
import CriticalEmbedding.Coefficients.Continuation.FiniteAvailability

/-! # Uniform lower-rank windows for the single elected material packet

A minor on each compact buffer is fixed before the next perturbation. The
same positive threshold works simultaneously for moving the original finite
coefficient, adding an arbitrary small matrix at any buffered mark, and
bounding the resulting determinant away from zero.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.NativeStress

open Function Set Module Bundle Manifold Matrix Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

/-- Restrict a compact marked family to finitely many fixed data charts.
Each chart is valid on the product of a common parameter ball and the
closure of its assigned open material region. -/
private theorem compactBufferedParameterCharts {P X T : Type*} [PseudoMetricSpace P]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] (a : P) (valid : T → Set (P×X))
    (openTest : ∀ j, IsOpen (valid j)) (atBase : ∀ x, ∃ j,(a,x)∈valid j) :
    ∃ (s : Finset T) (V : s → Set X) (δ : ℝ), 0<δ ∧ (univ : Set X)⊆⋃ j,V j ∧
      ∀ j, IsOpen (V j) ∧ IsCompact (closure (V j)) ∧ Metric.closedBall a δ ×ˢ closure (V j)⊆valid j.val := by
  classical
  let W (j : T) := (fun x : X => (a,x)) ⁻¹' valid j
  have openW (j) : IsOpen (W j) := (openTest j).preimage (continuous_const.prodMk continuous_id)
  have covers : (univ : Set X)⊆⋃ j,W j := fun x _ => mem_iUnion.mpr (atBase x)
  obtain ⟨s,V,cover,op,cl,compact⟩ := existsFiniteBufferedRefinement univ isCompact_univ W openW covers
  let extended (j : s) := (Prod.snd ⁻¹' (closure (V j))ᶜ) ∪ valid j.val
  have extOpen (j) : IsOpen (extended j) := (isClosed_closure.isOpen_compl.preimage continuous_snd).union (openTest j.val)
  have at₀ (j : s) (x : X) (_ : x∈(univ : Set X)) : (a,x)∈extended j := by
    by_cases hx : x∈closure (V j)
    · exact Or.inr (cl j hx)
    · exact Or.inl hx
  obtain ⟨δ,hδ,all⟩ := compactChartParameterNeighborhood univ isCompact_univ extended extOpen a at₀
  refine ⟨s,V,δ,hδ,cover,?_⟩
  intro j
  refine ⟨op j,compact j,?_⟩
  rintro ⟨p,x⟩ ⟨hp,hx⟩
  exact (all j ⟨hp,mem_univ x⟩).resolve_left (fun h => h hx)

section Native

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f
local notation "Par" => NormalCoefficientParameters n
local notation "Host" => HeldChartMark Model (n/20)
local notation "FC" => Fin (2*n-1) → ℝ
local notation "Ref" => ReferenceAmbient n
local notation "Frames" => Fin (2*n-1) → Host → StressCoordinateModel n
local notation "Rect" => RectBlock (n-1) (2*n-1)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance originalPacketCorankWindowCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

abbrev PacketLiftedMarks (n : ℕ) (M : Type*) (lo hi : ℝ) :=
  M × ((Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi)

def PacketLiftedMarks.physical {lo hi : ℝ} (t : PacketLiftedMarks n M lo hi) : PaidMark n M lo hi :=
  (t.1,(fun j => (((t.2.1 j).val : ℝ) : Real.Angle)),t.2.2)

theorem PacketLiftedMarks.onto {lo hi : ℝ} :
    Surjective (PacketLiftedMarks.physical (n := n) (M := M) (lo := lo) (hi := hi)) := by
  rintro ⟨x,ζ,p⟩
  let v (j) : Icc (-Real.pi) Real.pi := ⟨(ζ j).toReal,(ζ j).neg_pi_lt_toReal.le,(ζ j).toReal_le_pi⟩
  refine ⟨(x,v,p),?_⟩
  exact Prod.ext rfl (Prod.ext (funext fun j => Real.Angle.coe_toReal (ζ j)) rfl)

def PacketLiftedMarks.chart {lo hi : ℝ} (c : M) (t : PacketLiftedMarks n M lo hi) : Host :=
  (extChartAt IM c t.1,fun i => (t.2.1 i).val,t.2.2.val)

private theorem PacketLiftedMarks.continuous_chart {lo hi : ℝ} (c : M) :
    ContinuousOn (PacketLiftedMarks.chart (n := n) (lo := lo) (hi := hi) c) (Prod.fst ⁻¹' (extChartAt IM c).source) := by
  have hx : ContinuousOn (fun t : PacketLiftedMarks n M lo hi => extChartAt IM c t.1)
      (Prod.fst ⁻¹' (extChartAt IM c).source) :=
    (continuousOn_extChartAt (I := IM) c).comp continuous_fst.continuousOn (fun _ h => h)
  have hv : Continuous (fun t : PacketLiftedMarks n M lo hi => fun i => (t.2.1 i).val) :=
    continuous_pi fun i => continuous_subtype_val.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  exact hx.prodMk (hv.prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).continuousOn

/-- A fixed row-and-column minor on an original material chart. Its frame
is a frame of the actual paid kernel on the displayed open set. -/
structure PacketMinorPatch (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    (f : M → ReferenceAmbient n) where
  center : M
  anchor : M
  basis : Basis (Fin (n-1)) ℝ (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f anchor)
  frame : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n
  domain : Set (HeldChartMark (CriticalEmbedding.E n) (n/20))
  order : ℕ
  minimum : n-2≤order
  rows : Fin order ↪ Fin (n-1)
  cols : Fin order ↪ Fin (2*n-1)

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (lo hi : ℝ) (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (b : Basis (Fin n) ℝ (CriticalEmbedding.E n)) {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] NormalCoefficientParameters n)

local notation "Patch" => PacketMinorPatch n M f
local notation "Box" => PacketLiftedMarks n M lo hi
local notation "Raw" => Fin k → ℝ
local notation "Noise" => Raw × (Rect × ℝ)
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Bop" => originalSlowCompression seed «D» raw z m ρ sf θ d ds lo hi ε δ C code

def PacketMinorPatch.sound (P : Patch) : Prop :=
  IsOpen P.domain ∧ P.domain ⊆ (extChartAt IM P.center).target ×ˢ univ ∧
  (∀ i,ContDiffOn ℝ ∞ (P.frame i) P.domain) ∧
  (∀ y∈P.domain,LinearIndependent ℝ (fun j => P.frame j y) ∧
    Submodule.span ℝ (range fun j => P.frame j y)=(nativeIntegerHeldChart b P.center «D» raw z m ρ θ d ds δ C code ε y).ker) ∧
  ∀ l,ContDiffOn ℝ ∞ (frameOptionalRow «D» raw z sf ds b P.center P.frame l) P.domain

def PacketMinorPatch.matrix (P : Patch) (a : Raw) (u : Box) : Rect :=
  projectedPacketMatrix «D» raw z seed sf ds b coord P.center P.anchor P.frame P.basis (a,PacketLiftedMarks.chart P.center u)

def PacketMinorPatch.valid (P : Patch) (t : Noise×Box) : Prop :=
  t.2.1∈(extChartAt IM P.center).source ∧ PacketLiftedMarks.chart P.center t.2∈P.domain ∧
    t.1.2.2 < ‖((Matrix.of (P.matrix «D» raw z seed sf ds lo hi b coord t.1.1 t.2 + t.1.2.1)).submatrix P.rows P.cols).det‖

local notation "sound" => PacketMinorPatch.sound «D» raw z m ρ sf θ d ds ε δ C code b
local notation "accept" => PacketMinorPatch.valid «D» raw z seed sf ds lo hi b coord

/-- The minor stays strict under simultaneous changes of the physical
coefficient array and an independent additive error in the resulting
rectangular chart matrix. -/
theorem PacketMinorPatch.open_valid (P : Patch) (hP : sound P)
    (href : ContMDiff IM 𝓘(ℝ,Ref) ∞ f) (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Ref) f x)) :
    IsOpen {t : Noise×Box | accept P t} := by
  let c := P.center
  let Z : Set (Noise×Box) := {t | t.2.1∈(extChartAt IM c).source}
  let loc : Noise×Box → Host := fun t => PacketLiftedMarks.chart c t.2
  let base : Noise×Box → Raw×Host := fun t => (t.1.1,loc t)
  have zo : IsOpen Z := (isOpen_extChartAt_source (I := IM) c).preimage (continuous_fst.comp continuous_snd)
  have cl : ContinuousOn loc Z := (PacketLiftedMarks.continuous_chart c).comp continuous_snd.continuousOn (fun _ h => h)
  let O := Z∩loc ⁻¹' P.domain
  have oo : IsOpen O := cl.isOpen_inter_preimage zo hP.1
  have cb : ContinuousOn base O := (continuous_fst.comp continuous_fst).continuousOn.prodMk (cl.mono inter_subset_left)
  have cm := (projectedPacketMatrix_smooth «D» raw z seed sf ds b coord c P.anchor P.frame P.basis P.domain hP.2.1
    hP.2.2.2.2 href inj).continuousOn.comp cb (fun _ ht => ⟨mem_univ _,ht.2⟩)
  have noise : Continuous (fun t : Noise×Box => t.1.2.1) := continuous_fst.comp (continuous_snd.comp continuous_fst)
  let minor (A : Rect) := ((Matrix.of A).submatrix P.rows P.cols).det
  have cminor : Continuous minor := by
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply (P.cols j)).comp (continuous_apply (P.rows i))
  have det := (cminor.comp_continuousOn (cm.add noise.continuousOn)).norm
  have thresh : Continuous (fun t : Noise×Box => t.1.2.2) := continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hopen : IsOpen (O∩(fun t : Noise×Box =>
      ‖((Matrix.of (P.matrix «D» raw z seed sf ds lo hi b coord t.1.1 t.2 + t.1.2.1)).submatrix P.rows P.cols).det‖-t.1.2.2) ⁻¹' Ioi 0) :=
    (det.sub thresh.continuousOn).isOpen_inter_preimage oo isOpen_Ioi
  convert hopen using 1
  ext t
  simp only [Set.mem_setOf_eq, PacketMinorPatch.valid, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_Ioi, O, Z, loc, c, sub_pos, and_assoc]

/-- All rank-preserving inequalities hold on the same closed parameter
ball and compact lifted-mark buffers. The index sets of each displayed
minor stay fixed on its buffer. -/
theorem compactPacketCorankMargin (a₀ : Raw) (κ : ℝ)
    (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (good : ∀ t : PaidMark n M lo hi,finrank ℝ (Nrm t.1 ⧸ (Bop (coord a₀) t).range)≤1)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ sol)
    (href : ContMDiff IM 𝓘(ℝ,Ref) ∞ f) (inj : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Ref) f x)) :
    ∃ (s : Finset {P : Patch // sound P}) (V : s → Set Box) (η : ℝ), 0<η ∧
      (univ : Set Box)⊆⋃ j,V j ∧ ∀ j, IsOpen (V j) ∧ IsCompact (closure (V j)) ∧
        ∀ a∈Metric.closedBall a₀ η, ∀ y∈closure (V j), let P := j.val.val
          y.1∈(extChartAt IM P.center).source ∧ PacketLiftedMarks.chart P.center y∈P.domain ∧
            ∀ A : Rect, ‖A‖≤η → η < ‖((Matrix.of (P.matrix «D» raw z seed sf ds lo hi b coord a y+A)).submatrix P.rows P.cols).det‖ := by
  classical
  let J := {P : Patch // sound P}
  let base : Noise := (a₀,0,0)
  let test (j : J) := {t : Noise×Box | accept j.val t}
  have openTest (j : J) : IsOpen (test j) := PacketMinorPatch.open_valid «D» raw z seed m ρ sf θ d ds ε δ C code
    lo hi b coord j.val j.property href inj
  have baseTests (t : Box) : ∃ j : J,(base,t)∈test j := by
    let x := t.1
    let v := fun i => (t.2.1 i).val
    let p := t.2.2
    let y : Host := (extChartAt IM x x,v,p.val)
    let hx := mem_extChartAt_source (I := IM) x
    obtain ⟨U,ho,hy,sub,fr,sm,full,read,_⟩ := frames x x hx v p
    have hdim : finrank ℝ (Nrm x)=n-1 := referenceHorizontalNormal_finrank (I := IM) f
      (by simp [CriticalEmbedding.E]) x (inj x)
    let basis := Module.finBasisOfFinrankEq ℝ (Nrm x) hdim
    let A := Matrix.of (projectedPacketMatrix «D» raw z seed sf ds b coord x x fr basis (a₀,y))
    obtain ⟨E,hE⟩ := originalFrameKernelEquiv «D» raw z m ρ θ d ds ε δ C code lo hi b x x hx v p fr
      hf hs (full y hy).1 (full y hy).2
    let T := Bop (coord a₀) (PacketLiftedMarks.physical t)
    have rk : A.rank=finrank ℝ T.range := (projectedPacketMatrix_rank «D» raw z seed m ρ sf θ d ds
      ε δ C code lo hi b coord x x x hx v p fr basis hf E hE a₀).2 rfl
    have bill := T.range.finrank_quotient_add_finrank
    change finrank ℝ (Nrm x ⧸ T.range) + finrank ℝ T.range = finrank ℝ (Nrm x) at bill
    rw [hdim] at bill
    have cap : finrank ℝ (Nrm x ⧸ T.range)≤1 := good (PacketLiftedMarks.physical t)
    obtain ⟨i,j,hdet⟩ := existsInvertibleRectangularPivot A
    let P : Patch := ⟨x,x,basis,fr,U,A.rank,by omega,i,j⟩
    have soundP : sound P := ⟨ho,sub,sm,full,read⟩
    refine ⟨⟨P,soundP⟩,hx,hy,?_⟩
    change 0<‖((Matrix.of (projectedPacketMatrix «D» raw z seed sf ds b coord x x fr basis (a₀,y)+0)).submatrix i j).det‖
    rw [add_zero]
    exact norm_pos_iff.mpr hdet
  obtain ⟨s,V,η,hη,cover,works⟩ := compactBufferedParameterCharts base test openTest baseTests
  refine ⟨s,V,η,hη,cover,?_⟩
  intro j
  refine ⟨(works j).1,(works j).2.1,?_⟩
  intro a ha y hy P
  have applies (A : Rect) (hA : ‖A‖≤η) : ((a,A,η),y)∈test j.val := by
    apply (works j).2.2
    refine ⟨?_,hy⟩
    change dist (a,A,η) (a₀,(0:Rect),(0:ℝ))≤η
    change max (dist a a₀) (max (dist A 0) (dist η 0))≤η
    exact max_le ha (max_le (by simpa only [dist_zero_right] using hA) (by simp [Real.dist_eq,abs_of_pos hη]))
  have atZero := applies 0 (by simp [hη.le])
  exact ⟨atZero.1,atZero.2.1,fun A hA => (applies A hA).2.2⟩

/-- A fixed minor of the projected matrix bounds the corank of the
original material compression on every mark of the corresponding buffer. -/
theorem PacketMinorPatch.physical_corank (P : Patch) (hP : sound P) (a : Raw) (y : Box)
    (src : y.1∈(extChartAt IM P.center).source) (inside : PacketLiftedMarks.chart P.center y∈P.domain)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ sol)
    (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Ref) f x))
    (hdet : ((Matrix.of (P.matrix «D» raw z seed sf ds lo hi b coord a y)).submatrix P.rows P.cols).det≠0) :
    let t := PacketLiftedMarks.physical y
    finrank ℝ (Nrm t.1 ⧸ (Bop (coord a) t).range)≤1 := by
  intro t
  let loc := PacketLiftedMarks.chart P.center y
  let v := fun j => (y.2.1 j).val
  let B := Matrix.of (P.matrix «D» raw z seed sf ds lo hi b coord a y)
  have frame := hP.2.2.2.1 loc inside
  obtain ⟨E,hE⟩ := originalFrameKernelEquiv «D» raw z m ρ θ d ds ε δ C code lo hi b P.center y.1 src v y.2.2
    P.frame hf hs frame.1 frame.2
  have rank : B.rank ≤ finrank ℝ (Bop (coord a) t).range :=
    (projectedPacketMatrix_rank «D» raw z seed m ρ sf θ d ds ε δ C code lo hi b coord P.center P.anchor
      y.1 src v y.2.2 P.frame P.basis hf E hE a).1
  have pivot : (B.submatrix P.rows P.cols).rank=P.order := by simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  have avail := B.rank_submatrix_le P.rows P.cols
  rw [pivot] at avail
  have min := P.minimum
  have dim : finrank ℝ (Nrm t.1)=n-1 := referenceHorizontalNormal_finrank (I := IM) f
    (by simp [CriticalEmbedding.E]) t.1 (inj t.1)
  have bill := (Bop (coord a) t).range.finrank_quotient_add_finrank
  rw [dim] at bill
  omega

/-- All material components of the single parameter's corank bound persist
on a closed parameter ball around it. -/
theorem open_all_mark_corank_window (a₀ : Raw) (κ : ℝ)
    (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (good : ∀ t : PaidMark n M lo hi,finrank ℝ (Nrm t.1 ⧸ (Bop (coord a₀) t).range)≤1)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ sol)
    (href : ContMDiff IM 𝓘(ℝ,Ref) ∞ f) (inj : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Ref) f x)) :
    ∃ η>0,∀ a∈Metric.closedBall a₀ η, ∀ t : PaidMark n M lo hi,
      finrank ℝ (Nrm t.1 ⧸ (Bop (coord a) t).range)≤1 := by
  obtain ⟨s,V,η,hη,cov,charts⟩ := compactPacketCorankMargin «D» raw z seed m ρ sf θ d ds ε δ C code lo hi metric b coord
    a₀ κ frames good hf hs href inj
  refine ⟨η,hη,?_⟩
  intro a ha t
  obtain ⟨y,rfl⟩ := PacketLiftedMarks.onto t
  obtain ⟨j,hy⟩ := mem_iUnion.mp (cov (mem_univ y))
  let P := j.val.val
  obtain ⟨src,hU,margin⟩ := (charts j).2.2 a ha y (subset_closure hy)
  have lower := margin 0 (by simp [hη.le])
  rw [add_zero] at lower
  exact P.physical_corank «D» raw z seed m ρ sf θ d ds ε δ C code lo hi b coord j.val.property a y src hU hf hs inj
    (norm_pos_iff.mp (hη.trans lower))

/-- Intersect the projected Schur election with a prescribed positive
parameter region and retain a common quantitative window on the chosen
point. Every complete frame and every allowed future chart error uses
the same point of the original parameter space. -/
theorem ElectedPulseGeometry.elect_buffered_corank_margin (weight : Fin 4 → M → ℝ) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ sol)
    (href : ContMDiff IM 𝓘(ℝ,Ref) ∞ f) (inj : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Ref) f x))
    (P : Set Raw) (hP : 0<volume P) (sub : ∀ a∈P,coord a∈Metric.closedBall (0 : Par) rad) :
    let S₀ := materialPulseLower 4
    let S₁ := materialPulseUpper 4
    let marks := PacketLiftedMarks n M S₀ S₁
    ∃ a₀∈P, ∃ (s : Finset {J : Patch // sound J}) (V : s → Set marks) (η : ℝ),
      0<η ∧ (univ : Set marks)⊆⋃ j,V j ∧
      (∀ j, IsOpen (V j) ∧ IsCompact (closure (V j)) ∧
        ∀ a∈Metric.closedBall a₀ η, ∀ y∈closure (V j), let J := j.val.val
          y.1∈(extChartAt IM J.center).source ∧ PacketLiftedMarks.chart J.center y∈J.domain ∧
            ∀ A : Rect, ‖A‖≤η → η < ‖((Matrix.of (J.matrix «D» raw z seed sf ds S₀ S₁ b coord a y+A)).submatrix J.rows J.cols).det‖) ∧
      ∀ a∈Metric.closedBall a₀ η, ∀ (t : PaidMark n M S₀ S₁) {q : ℕ}
        (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
        (e : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm t.1),
        let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε t
        let R := originalFourierResidual (I := IM) «D» raw z sf ds t.1 (fun l => seed.parameterNormal t.1 (coord a l)) t.2.1
        let full := completePacketOperator names e G R
        let c := finrank ℝ ((Fin q → ℝ) ⧸ full.range)
        c≤1 ∧ finrank ℝ full.ker=n+c ∧ finrank ℝ full.range+c=q := by
  intro lo' hi' marks
  obtain ⟨κ,hκ,geometry,every,_,fields⟩ := geom
  let fixed : M → Icc lo' hi' := fun _ => ⟨lo',le_rfl,(materialPulseInterval 4).2.1.le⟩
  have rank (a : Par) (ha : a∈Metric.closedBall (0 : Par) rad) (i : OldLine n) (x : M) :
      3≤finrank ℝ (seed.deformed a i x).toLinearMap.range := by
    have supply := (fields a ha).1 1 le_rfl fixed (fun _ => 0) 0 0 (fun _ => 1) (fun _ => 0)
    exact (supply.2.2.2.2.1 i x).1
  have ae := ae_originalPacket_corank_le_one «D» raw z seed m ρ sf θ d ds ε δ C code lo' hi' metric b coord rad κ hκ geometry.2.1
    rank hf hs href inj
  have pick (pred : (Fin k → ℝ) → Prop) (h : ∀ᵐ a ∂volume, pred a) : ∃ a∈P, pred a := by
    by_contra none
    apply hP.ne'
    exact measure_mono_null (fun a ha hpa => none ⟨a,ha,hpa⟩) (ae_iff.mp h)
  obtain ⟨a₀,ha,good⟩ := pick _ ae
  obtain ⟨s,V,η,hη,cov,patch⟩ := compactPacketCorankMargin «D» raw z seed m ρ sf θ d ds ε δ C code lo' hi'
    metric b coord a₀ κ geometry.2.1 (good (sub a₀ ha)) hf hs href inj
  refine ⟨a₀,ha,s,V,η,hη,cov,patch,?_⟩
  intro a hta t q names e G R full c
  obtain ⟨y,hy⟩ := PacketLiftedMarks.onto t
  obtain ⟨j,hj⟩ := mem_iUnion.mp (cov (mem_univ y))
  let J := j.val.val
  obtain ⟨src,dom,margin⟩ := (patch j).2.2 a hta y (subset_closure hj)
  have lower := margin 0 (by simp [hη.le])
  rw [add_zero] at lower
  have cap := J.physical_corank «D» raw z seed m ρ sf θ d ds ε δ C code lo' hi' b coord j.val.property a y
    src dom hf hs inj (norm_pos_iff.mp (hη.trans lower))
  rw [hy] at cap
  have dims := originalPacket_stratum_dimensions «D» raw z seed m ρ sf θ d ds ε δ C code t metric b names e (coord a) (every t).1
  have ident : c=finrank ℝ (Nrm t.1 ⧸ (R.domRestrict G.ker).range) := dims.1
  rw [ident]
  exact ⟨cap,dims.2.2.1,dims.2.1⟩

end Native

#print axioms compactPacketCorankMargin
#print axioms PacketMinorPatch.physical_corank
#print axioms open_all_mark_corank_window
#print axioms ElectedPulseGeometry.elect_buffered_corank_margin

end CriticalEmbedding.Coefficients.NativeStress
