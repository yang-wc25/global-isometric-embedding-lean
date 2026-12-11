import CriticalEmbedding.Coefficients.MovingEquationChange
import CriticalEmbedding.Coefficients.PhysicalMarkSectionCoordinates

/-!
# Original compressed equation in overlapping marked charts

Both sets of rows come from the actual held-stress frame with the same
slow point, pulse, raw fields, integer, and master code. Local changes
of frame intertwine the physical section for every deformation
parameter. At each marked zero this gives a commuting square for the
parameter derivative and another for the projective mark derivative.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter MeasureTheory Matrix Bundle Manifold Stress GlobalEmbedding.Paper Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
  IncidenceOrientation Module
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff InnerProductSpace TensorProduct BigOperators Classical AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] : IsClosed (symmetricSquareRelations F : Set (F ⊗[ℝ] F)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] : NormedAddCommGroup (SymmetricSquare F) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations F)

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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (x : M)
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ}
  (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) (pulse : Icc lo hi)

local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (y : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i y
local notation "Hold" => originalIntegerHeld (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := pulse)

local notation "Marks" => Equatorial.ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

local notation "ephys" => originalStressFrame (I := Iₘ) b x x (mem_extChartAt_source (I := Iₘ) x)
local notation "Hchart" => nativeIntegerHeldChart (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (code := code) b x «D» raw z m ρ θ d ds δ C ε
local notation:max "ω₀" α:arg => (fun i => (α i : Real.Angle))
local notation:max "host₀" α:arg => ((extChartAt Iₘ x x,α,Subtype.val pulse) : Host)

open Equatorial MarkedDerivativeNaturality

local notation "Mod" => ProjectorModel n (n-1)
local notation "Frame" => (Fin (2*n-1) → Host → StressCoordinateModel n)
local notation "physical" => physicalMarkSection seed x «D» raw z m ρ sf θ d ds lo hi ε δ C code pulse
local notation:max "rows" r:arg fr:arg lift:arg => markedFrameSection seed «D» raw z sf ds b lo hi x pulse r fr lift

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos «D».name
      (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin («D».beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i point) ε))

def originalReadAt (fr : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n)
    (u : Fin (n/20) → ℝ) (i : Fin (2*n-1)) : Old x := ephys (fr i (host₀ u))

def heldWindow (fr : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n)
    (u : Fin (n/20) → ℝ) : Prop := ∃ U : Set Host,IsOpen U ∧ (host₀ u)∈U ∧
  (∀ i,ContDiffOn ℝ ∞ (fr i) U) ∧ ∀ y∈U,LinearIndependent ℝ (fun i => fr i y) ∧
    Submodule.span ℝ (range fun i => fr i y)=(Hchart y).toLinearMap.ker

local notation "win" => heldWindow x «D» raw z m ρ θ d ds b lo hi ε δ C code pulse
local notation "atRow" => originalReadAt x b lo hi pulse
local notation "wb" => physicalHeldBasis x «D» raw z m ρ θ d ds b lo hi ε δ C code pulse hf hs

theorem heldWindow_reads (fr : Frame) (u : Ang) (valid : win fr u) :
    (∀ i,ContinuousAt (fun v => atRow fr v i) u) ∧
      ∀ᶠ v in 𝓝 u,LinearIndependent ℝ (fun i => fr i (host₀ v)) ∧
        Submodule.span ℝ (range fun i => fr i (host₀ v))=(Hchart (host₀ v)).toLinearMap.ker := by
  obtain ⟨U,op,atU,sm,ker⟩ := valid
  have foot : Continuous (fun v : Ang => host₀ v) := continuous_const.prodMk (continuous_id.prodMk continuous_const)
  constructor
  · intro i
    have inChart : ContinuousAt (fun v : Ang => fr i (host₀ v)) u :=
      ContinuousAt.comp (f := fun v : Ang => host₀ v) (g := fr i) (x := u)
        ((sm i).continuousOn.continuousAt (op.mem_nhds atU)) foot.continuousAt
    exact ContinuousAt.comp (f := fun v : Ang => fr i (host₀ v)) (g := ⇑ephys) (x := u)
      (ephys).continuous.continuousAt inChart
  · filter_upwards [foot.continuousAt.preimage_mem_nhds (op.mem_nhds atU)] with v hv
    exact ker _ hv

include hf hs in
theorem physical_equation_at_record (fr : Frame) (bN : Basis (Fin (n-1)) ℝ (Nrm x)) (j : Fin (n-1))
    (u : Mod) (k : Marks) (eq : chartMark (SparseIntegerCharacters.oldRows z) bN j u=k)
    (ind : LinearIndependent ℝ (fun i => fr i (host₀ u.1)))
    (sp : Submodule.span ℝ (range fun i => fr i (host₀ u.1))=(Hchart (host₀ u.1)).toLinearMap.ker)
    (a : Basis (Fin (2*n-1)) ℝ (K k.val.1)) (read : ∀ i,(a i : Old x)=atRow fr u.1 i) (r : Par) :
    equationAtRecord (SparseIntegerCharacters.oldRows z) K bN j u k eq a (physical r k)=
      rows r fr (normalizedMarkLift bN j u) := by
  subst k
  have same : a=wb fr u.1 ind sp := by
    apply DFunLike.ext
    intro i
    apply Subtype.ext
    exact (read i).trans
      (physicalHeldBasis_apply x «D» raw z m ρ θ d ds b lo hi ε δ C code pulse hf hs fr u.1 ind sp i).symm
  subst a
  exact original_marked_section_coordinates seed x «D» raw z m ρ sf θ d ds b lo hi ε δ C code pulse
    hf hs fr bN j u ind sp r

include hf hs in
theorem physical_basis_at_record (fr : Frame) (bN : Basis (Fin (n-1)) ℝ (Nrm x)) (j : Fin (n-1))
    (u : Mod) (k : Marks) (eq : chartMark (SparseIntegerCharacters.oldRows z) bN j u=k)
    (ind : LinearIndependent ℝ (fun i => fr i (host₀ u.1)))
    (sp : Submodule.span ℝ (range fun i => fr i (host₀ u.1))=(Hchart (host₀ u.1)).toLinearMap.ker) :
    ∃ a : Basis (Fin (2*n-1)) ℝ (K k.val.1),∀ i,(a i : Old x)=atRow fr u.1 i := by
  subst k
  exact ⟨wb fr u.1 ind sp,
    physicalHeldBasis_apply x «D» raw z m ρ θ d ds b lo hi ε δ C code pulse hf hs fr u.1 ind sp⟩

variable (b₁ b₂ : Basis (Fin (n-1)) ℝ (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) (j : Fin (n-1))
  (d₂ : ProjectorChartIndex n (n-1) (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))
  (fr₁ fr₂ : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n)

local notation "A₀" => (SparseIntegerCharacters.oldRows z)
local notation "sw" => switchChart A₀ b₁ j b₂ d₂
local notation:max "mark₁" k:arg => chartMark A₀ b₁ j k
local notation:max "mark₂" k:arg => chartMark A₀ b₂ d₂.pivot k
local notation:max "left₁" k:arg => normalizedMarkLift b₁ j k
local notation:max "left₂" k:arg => normalizedMarkLift b₂ d₂.pivot k
local notation "S₁" => (fun v : Par×Mod => rows (Prod.fst v) fr₁ (left₁ (Prod.snd v)))
local notation "S₂" => (fun v : Par×Mod => rows (Prod.fst v) fr₂ (left₂ (Prod.snd v)))
local notation "readEq" => physical_equation_at_record seed x «D» raw z m ρ sf θ d ds b lo hi ε δ C code pulse hf hs
local notation "actualBasis" => physical_basis_at_record (f := f) x «D» raw z m ρ θ d ds b lo hi ε δ C code pulse hf hs
local notation "windowRead" => heldWindow_reads x «D» raw z m ρ θ d ds b lo hi ε δ C code pulse

theorem differentiableAt_fixed_mark {P Q Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : P × Q → Y} {p : P} {q : Q}
    (h : DifferentiableAt ℝ F (p,q)) : DifferentiableAt ℝ (fun r => F (r,q)) p := by
  change DifferentiableAt ℝ (F ∘ fun r : P => (r,q)) p
  exact h.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p q).differentiableAt

include hf hs in
/-- The same output equivalence works for the original parameter map,
its derivative in every parameter direction and its derivative in every
mark direction. The exact two held bases are retained in the result. -/
theorem physical_marked_chart_change (k : Mod) (target : mark₁ k∈chartMarkTarget A₀ b₂ d₂)
    (w₁ : win fr₁ k.1) (w₂ : win fr₂ (sw k).1) (p : Par)
    (h₁ : DifferentiableAt ℝ S₁ (p,k)) (h₂ : DifferentiableAt ℝ S₂ (p,sw k))
    (zero : S₁ (p,k)=0) :
    let m₀ := mark₁ k
    let eq := switchChart_records A₀ b₁ j b₂ d₂ k target
    let t := switchChartDerivative A₀ b₁ j b₂ d₂ k target
    ∃ (a a' : Basis (Fin (2*n-1)) ℝ (K m₀.val.1)) (d₀ : Frm ≃L[ℝ] Frm),
      (∀ i,(a i : Old x)=atRow fr₁ k.1 i) ∧ (∀ i,(a' i : Old x)=atRow fr₂ (sw k).1 i) ∧
      (∀ y,d₀ (chartEquationEquiv A₀ b₁ j k K a y)=equationAtRecord A₀ K b₂ d₂.pivot (sw k) m₀ eq a' y) ∧
      (∀ r,d₀ (S₁ (r,k))=S₂ (r,sw k)) ∧
      (∀ h,d₀ (fderiv ℝ (fun r => S₁ (r,k)) p h)=fderiv ℝ (fun r => S₂ (r,sw k)) p h) ∧
      (∀ v,d₀ (fderiv ℝ (fun u => S₁ (p,u)) k v)=fderiv ℝ (fun u => S₂ (p,u)) (sw k) (t v)) := by
  intro m₀ eq t
  obtain ⟨c₁,v₁⟩ := windowRead fr₁ k.1 w₁
  obtain ⟨c₂,v₂⟩ := windowRead fr₂ (sw k).1 w₂
  have smooth := switchChart_smoothAt A₀ b₁ j b₂ d₂ k target
  let u₁ (s : Mod) (i : Fin (2*n-1)) : Old x := atRow fr₁ s.1 i
  let u₂ (s : Mod) (i : Fin (2*n-1)) : Old x := atRow fr₂ (sw s).1 i
  have fstCont : ContinuousAt (Prod.fst : Mod → Ang) k := continuousAt_fst
  have live₁ := fstCont.preimage_mem_nhds v₁
  have live₂ := smooth.continuousAt.fst.preimage_mem_nhds v₂
  have bases : ∀ᶠ w in 𝓝 k,∃ a a' : Basis (Fin (2*n-1)) ℝ (K (mark₁ w).val.1),
      (∀ i,(a i : Old x)=u₁ w i) ∧ (∀ i,(a' i : Old x)=u₂ w i) := by
    filter_upwards [live₁,live₂,switchChart_records_near A₀ b₁ j b₂ d₂ k target] with w l₁ l₂ ew
    obtain ⟨a,ha⟩ := actualBasis fr₁ b₁ j w (mark₁ w) rfl l₁.1 l₁.2
    obtain ⟨a',ha'⟩ := actualBasis fr₂ b₂ d₂.pivot (sw w) (mark₁ w) ew l₂.1 l₂.2
    exact ⟨a,a',ha,ha'⟩
  obtain ⟨B,cont,reads⟩ := exists_equation_change A₀ K b₁ j b₂ d₂ k target u₁ u₂
    (fun i => ContinuousAt.comp (f := Prod.fst) (g := fun v => atRow fr₁ v i) (x := k) (c₁ i) fstCont)
    (fun i => ContinuousAt.comp (f := fun z : Mod => (sw z).1) (g := fun v => atRow fr₂ v i)
      (x := k) (c₂ i) smooth.continuousAt.fst) bases
  obtain ⟨_,a,a',ha,ha',compare⟩ := mem_of_mem_nhds reads
  let e₁ := chartEquationEquiv A₀ b₁ j k K a
  let e₂ := equationAtRecord A₀ K b₂ d₂.pivot (sw k) m₀ eq a'
  let d₀ : Frm ≃L[ℝ] Frm := (e₁.symm.trans e₂).toContinuousLinearEquiv
  have atPt : B k=d₀.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨y,rfl⟩ := e₁.surjective v
    exact (compare y).trans (congrArg e₂ (e₁.symm_apply_apply y).symm)
  have physicalEq : ∀ᶠ u in 𝓝 k, ∀ r,B u (S₁ (r,u))=S₂ (r,sw u) := by
    filter_upwards [reads,live₁,live₂] with u hu hs₁ hs₂
    obtain ⟨e,a₁,a₂,t₁,t₂,cmp⟩ := hu
    intro r
    have left := readEq fr₁ b₁ j u (mark₁ u) rfl hs₁.1 hs₁.2 a₁ t₁ r
    have right := readEq fr₂ b₂ d₂.pivot (sw u) (mark₁ u) e hs₂.1 hs₂.2 a₂ t₂ r
    exact (congrArg (B u) left.symm).trans ((cmp (physical r (mark₁ u))).trans right)
  have fixed := mem_of_mem_nhds physicalEq
  refine ⟨a,a',d₀,ha,ha',fun y => congrArg e₂ (e₁.symm_apply_apply y),?_,?_,?_⟩
  · intro r
    exact (DFunLike.congr_fun atPt (S₁ (r,k))).symm.trans (fixed r)
  · intro h
    have d1 : DifferentiableAt ℝ (fun r : Par => S₁ (r,k)) p :=
      differentiableAt_fixed_mark (F := S₁) h₁
    have d2 : DifferentiableAt ℝ (fun r : Par => S₂ (r,sw k)) p :=
      differentiableAt_fixed_mark (F := S₂) h₂
    have cmp := (d₀.toContinuousLinearMap.hasFDerivAt.comp p d1.hasFDerivAt).unique
      (d2.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r =>
        (DFunLike.congr_fun atPt (S₁ (r,k))).symm.trans (fixed r)))
    exact DFunLike.congr_fun cmp h
  · intro v
    have d1 : DifferentiableAt ℝ (fun u : Mod => S₁ (p,u)) k := h₁.comp k (hasFDerivAt_prodMk_right (𝕜 := ℝ) p k).differentiableAt
    have d2 : DifferentiableAt ℝ (fun u : Mod => S₂ (p,u)) (sw k) := h₂.comp (sw k) (hasFDerivAt_prodMk_right (𝕜 := ℝ) p (sw k)).differentiableAt
    have cmp := chart_change (fun u => S₁ (p,u)) (fun u => S₂ (p,u)) sw k d1 d2
      (smooth.differentiableAt (by simp)) zero B cont (physicalEq.mono fun u h => (h p).symm)
    have atV := (DFunLike.congr_fun cmp v).symm
    rw [atPt] at atV
    rw [show t v=fderiv ℝ sw k v from switchChartDerivative_apply A₀ b₁ j b₂ d₂ k target v]
    exact atV

#print axioms physical_equation_at_record
#print axioms physical_marked_chart_change

end CriticalEmbedding.Coefficients.FlagStarRows

