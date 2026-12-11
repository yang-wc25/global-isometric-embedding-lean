import CriticalEmbedding.Coefficients.EnergyHemisphereTransition
import CriticalEmbedding.Coefficients.EnergyMarkedOrientation
/-! Comparison of the whole energy/polynomial parameter chart and the
actual marked equation chart at the same time. The equations may use
different independent sphere centers, held bases and projective pivots.
The matrix on the residual equations comes from the same original
functional on the recorded line and the physical held kernel. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open Set Function Filter Manifold Module
open scoped Topology Classical ContDiff
open Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle BigOperators InnerProductSpace

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

private theorem energy_fixed_parameter_differentiableAt {P Q Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : P × Q → Y} {p : P} {k : Q}
    (h : DifferentiableAt ℝ F (p,k)) : DifferentiableAt ℝ (fun u => F (p,u)) k := by
  change DifferentiableAt ℝ (F ∘ fun u : Q => (p,u)) k
  exact h.comp k (hasFDerivAt_prodMk_right (𝕜 := ℝ) p k).differentiableAt

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,Subtype.val s) : Host))
local notation "Row" => frameOptionalRow «D» raw z sf ds b x
local notation "Read" => originalNominatedRead «D» raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
variable (a₁ a₂ : EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)
  (b₁ b₂ : Basis (Fin (n-1)) ℝ (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) (i₁ : Fin (n-1))
  (i₂ : ProjectorChartIndex n (n-1) (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))
  (fr₁ fr₂ : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n)
  (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos «D».name
      (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin («D».beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i point) ε))

local notation "P₁" => (EnergyTangentProduct (Subtype.val a₁) × Pol)
local notation "P₂" => (EnergyTangentProduct (Subtype.val a₂) × Pol)
local notation "φ" => polynomialChartChange (Z := Pol) R a₁ a₂
local notation "dom" => polynomialOverlap (Z := Pol) R a₁ a₂
local notation "S₁" => spherePolynomialEquation (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) «D» raw z sf ds x s c b R a₁ b₁ i₁ fr₁
local notation "S₂" => spherePolynomialEquation (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) «D» raw z sf ds x s c b R a₂ b₂ i₂.pivot fr₂
local notation "A₀" => (SparseIntegerCharacters.oldRows z)
local notation "sw" => switchChart A₀ b₁ i₁ b₂ i₂
local notation:max "mk₁" k:arg => chartMark A₀ b₁ i₁ k
local notation:max "mk₂" k:arg => chartMark A₀ b₂ i₂.pivot k
local notation "readEq" => energy_equation_coordinates (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
local notation "energy" => energyEquationFiber (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "win" => heldWindow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) x «D» raw z m ρ θ d ds b ε δ C s
local notation "row" => originalReadAt (n := n) (M := M) (lo := lo) (hi := hi) x b s
local notation "bases" => physical_basis_at_record (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) x «D» raw z m ρ θ d ds b ε δ C s hf hs
local notation "windowRead" => heldWindow_reads (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) x «D» raw z m ρ θ d ds b ε δ C s

include hR hf hs in
/-- These are the actual parameter and mark Jacobians of the full
original energy equation after the two independent changes of chart. -/
theorem energy_marked_change (k : Mod) (target : mk₁ k∈chartMarkTarget A₀ b₂ i₂)
    (w₁ : win fr₁ k.1) (w₂ : win fr₂ (sw k).1) (p : P₁) (whereP : p∈dom)
    (diff₁ : DifferentiableAt ℝ S₁ (p,k)) (diff₂ : DifferentiableAt ℝ S₂ (φ p,sw k))
    (zero : S₁ (p,k)=0) :
    let m₀ := mk₁ k
    let record := switchChart_records A₀ b₁ i₁ b₂ i₂ k target
    let t := switchChartDerivative A₀ b₁ i₁ b₂ i₂ k target
    ∃ (W W' : Basis (Fin (2*n-1)) ℝ (K m₀.val.1)) (D₀ : FC ≃L[ℝ] FC),
      (∀ i,(W i : Old x)=row fr₁ k.1 i) ∧ (∀ i,(W' i : Old x)=row fr₂ (sw k).1 i) ∧
      (∀ v,D₀ (chartEquationEquiv A₀ b₁ i₁ k K W v)=equationAtRecord A₀ K b₂ i₂.pivot (sw k) m₀ record W' v) ∧
      (∀ q∈dom,D₀ (S₁ (q,k))=S₂ (φ q,sw k)) ∧
      (∀ v,D₀ (fderiv ℝ (fun q => S₁ (q,k)) p v)=
        fderiv ℝ (fun q => S₂ (q,sw k)) (φ p) (fderiv ℝ φ p v)) ∧
      (∀ v,D₀ (fderiv ℝ (fun z => S₁ (p,z)) k v)=fderiv ℝ (fun z => S₂ (φ p,z)) (sw k) (t v)) := by
  intro m₀ record t
  obtain ⟨c₁,v₁⟩ := windowRead fr₁ k.1 w₁
  obtain ⟨c₂,v₂⟩ := windowRead fr₂ (sw k).1 w₂
  have sm := switchChart_smoothAt A₀ b₁ i₁ b₂ i₂ k target
  let r₁ (u : Mod) (i : Fin (2*n-1)) : Old x := row fr₁ u.1 i
  let r₂ (u : Mod) (i : Fin (2*n-1)) : Old x := row fr₂ (sw u).1 i
  have fst : ContinuousAt (Prod.fst : Mod → Ang) k := continuousAt_fst
  have left := fst.preimage_mem_nhds v₁
  have right := sm.continuousAt.fst.preimage_mem_nhds v₂
  have exist : ∀ᶠ u in 𝓝 k,∃ W W' : Basis (Fin (2*n-1)) ℝ (K (mk₁ u).val.1),
      (∀ i,(W i : Old x)=r₁ u i) ∧ (∀ i,(W' i : Old x)=r₂ u i) := by
    filter_upwards [left,right,switchChart_records_near A₀ b₁ i₁ b₂ i₂ k target] with u hl hr eq
    obtain ⟨W,w⟩ := bases fr₁ b₁ i₁ u (mk₁ u) rfl hl.1 hl.2
    obtain ⟨W',w'⟩ := bases fr₂ b₂ i₂.pivot (sw u) (mk₁ u) eq hr.1 hr.2
    exact ⟨W,W',w,w'⟩
  have firstRows (i : Fin (2*n-1)) : ContinuousAt (fun u : Mod => r₁ u i) k :=
    ContinuousAt.comp (f := Prod.fst) (g := fun v : Ang => row fr₁ v i) (x := k) (c₁ i) fst
  have secondRows (i : Fin (2*n-1)) : ContinuousAt (fun u : Mod => r₂ u i) k :=
    ContinuousAt.comp (f := fun u : Mod => (sw u).1) (g := fun v : Ang => row fr₂ v i)
      (x := k) (c₂ i) sm.continuousAt.fst
  obtain ⟨matrix,cont,probes⟩ := exists_equation_change A₀ K b₁ i₁ b₂ i₂ k target r₁ r₂
    firstRows secondRows exist
  obtain ⟨_,W,W',hw,hw',eqs⟩ := mem_of_mem_nhds probes
  let L := chartEquationEquiv A₀ b₁ i₁ k K W
  let L' := equationAtRecord A₀ K b₂ i₂.pivot (sw k) m₀ record W'
  let d₀ : FC ≃L[ℝ] FC := (L.symm.trans L').toContinuousLinearEquiv
  have atPoint : matrix k=d₀.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨h,rfl⟩ := L.surjective v
    exact (eqs h).trans (congrArg L' (L.symm_apply_apply h).symm)
  have actual : ∀ᶠ u in 𝓝 k,∀ q∈dom,matrix u (S₁ (q,u))=S₂ (φ q,sw u) := by
    filter_upwards [probes] with u h
    obtain ⟨eq,V,V',wv,wv',compare⟩ := h
    intro q hq
    have h₁ := readEq a₁ b₁ i₁ hf fr₁ q u (mk₁ u) rfl V wv
    have h₂ := readEq a₂ b₂ i₂.pivot hf fr₂ (φ q) (sw u) (mk₁ u) eq V' wv'
    let fiber (value : HostCoeffs×Pol) : equationFiber A₀ K (mk₁ u) :=
      energy value.1 value.2 (mk₁ u)
    let coordinates := equationAtRecord A₀ K b₂ i₂.pivot (sw u) (mk₁ u) eq V'
    have same : fiber (energyHemisphereFamily R a₂.val (φ q).1,(φ q).2) =
        fiber (energyHemisphereFamily R a₁.val q.1,q.2) :=
      congrArg fiber (polynomialChange_same (Z := Pol) R hR a₁ a₂ q hq)
    have targetRead : coordinates (fiber (energyHemisphereFamily R a₁.val q.1,q.2))=S₂ (φ q,sw u) :=
      (congrArg (fun v : equationFiber A₀ K (mk₁ u) => coordinates v) same).symm.trans h₂
    exact (congrArg (matrix u) h₁.symm).trans
      ((compare (fiber (energyHemisphereFamily R a₁.val q.1,q.2))).trans targetRead)
  have center := mem_of_mem_nhds actual
  have values (q : P₁) (hq : q∈dom) : d₀ (S₁ (q,k))=S₂ (φ q,sw k) :=
    (congrArg (fun T : FC →L[ℝ] FC => T (S₁ (q,k))) atPoint).symm.trans (center q hq)
  refine ⟨W,W',d₀,hw,hw',fun v => congrArg L' (L.symm_apply_apply v),values,?_,?_⟩
  · intro v
    have d₁ : DifferentiableAt ℝ (fun q : P₁ => S₁ (q,k)) p :=
      differentiableAt_fixed_mark (F := S₁) diff₁
    have d₂ : DifferentiableAt ℝ (fun q : P₂ => S₂ (q,sw k)) (φ p) :=
      differentiableAt_fixed_mark (F := S₂) diff₂
    have op := (polynomialOverlap_open (Z := Pol) R hR a₁ a₂).mem_nhds whereP
    have diff : ContDiffAt ℝ ∞ φ p := (polynomialChange_smooth (Z := Pol) R hR a₁ a₂).contDiffAt op
    have h := parameter_change (fun q => S₁ (q,k)) (fun q => S₂ (q,sw k)) φ p d₁ d₂
      (diff.differentiableAt (by simp)) d₀.toContinuousLinearMap (by
        filter_upwards [op] with w hw
        exact (values w hw).symm)
    exact (congrArg (fun T : P₁ →L[ℝ] FC => T v) h).symm
  · intro v
    have d₁ : DifferentiableAt ℝ (fun u : Mod => S₁ (p,u)) k :=
      energy_fixed_parameter_differentiableAt (F := S₁) diff₁
    have d₂ : DifferentiableAt ℝ (fun u : Mod => S₂ (φ p,u)) (sw k) :=
      energy_fixed_parameter_differentiableAt (F := S₂) diff₂
    have h := chart_change (fun u => S₁ (p,u)) (fun u => S₂ (φ p,u)) sw k d₁ d₂
      (sm.differentiableAt (by simp)) zero matrix cont (actual.mono fun u hu => (hu p whereP).symm)
    have hv := (congrArg (fun T : Mod →L[ℝ] FC => T v) h).symm
    rw [atPoint] at hv
    rw [show t v=fderiv ℝ sw k v from switchChartDerivative_apply A₀ b₁ i₁ b₂ i₂ k target v]
    exact hv

#print axioms energy_marked_change

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

