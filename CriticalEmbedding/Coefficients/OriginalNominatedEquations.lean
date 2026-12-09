import CriticalEmbedding.Coefficients.NominatedExceptionalCharts
import CriticalEmbedding.Coefficients.NativeEquatorialFibers

/-! The scalar equations in the chart counts use the actual polynomial
variables and every original masked optional row at the nominated mark. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle Function Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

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

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type*} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "K" => (fun a : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) D raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

def originalNominatedOffset (fr : Fr) (v : Ang) (l : Nrm x) (u : Pol) : FC :=
  let y : Host := (extChartAt I₀ x x,v,s.val)
  let e := originalStressFrame (I := I₀) b x x (mem_extChartAt_source (I := I₀) x)
  fun k => inner ℝ l (angularPolynomialValue c u (fun i => (v i : Real.Angle)) (e (fr k y)))

def originalNominatedRead (fr : Fr) (v : Ang) (l : Nrm x) :
    FourColumnFamily n (Nrm x) →L[ℝ] FC :=
  let y : Host := (extChartAt I₀ x x,v,s.val)
  columnFirstRead (fun i => (frameOptionalRow (I := I₀) D raw z sf ds b x fr i y).toLinearMap) l
    (integerEnergyValue z.oldRows (fun i => (v i : Real.Angle)))

theorem originalNominated_entry (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (fr : Fr) (v : Ang) (l : Nrm x) (B : OldLine n → FourEnergy →ₗ[ℝ] Nrm x) (u : Pol) (k : Fin (2*n-1)) :
    let θ₀ i : Real.Angle := v i
    let y : Host := (extChartAt I₀ x x,v,s.val)
    let e := originalStressFrame (I := I₀) b x x (mem_extChartAt_source (I := I₀) x)
    (originalNominatedRead D raw z sf ds x s b fr v l (fun i => fourEnergyColumns (B i))+
      originalNominatedOffset x s c b fr v l u) k =
      inner ℝ l (originalFourierResidual (I := I₀) D raw z sf ds x B θ₀ (e (fr k y))+angularPolynomialValue c u θ₀ (e (fr k y))) := by
  intro θ₀ y e
  let hx := mem_extChartAt_source (I := I₀) x
  have eq (i : OldLine n) : frameOptionalRow (I := I₀) D raw z sf ds b x fr i y (Pi.single k 1)=
      originalMaskedOptional (I := I₀) D raw z sf ds x i (e (fr k y)) := by
    have he := frameOptionalRow_original (I := I₀) D raw z sf ds b x hf fr i x hx v s.val (Pi.single k 1)
    simpa [y,e,Pi.single_apply,ite_smul] using he
  simp only [originalNominatedRead,originalNominatedOffset,Pi.add_apply,columnFirstRead_eval,energyColumnOperator_apply,
    ContinuousLinearMap.coe_coe,
    originalFourierResidual,LinearMap.sum_apply,LinearMap.smulRight_apply,inner_add_right,inner_sum,real_inner_smul_right]
  change (∑ i,frameOptionalRow (I := I₀) D raw z sf ds b x fr i y (Pi.single k 1) *
    inner ℝ l (B i (integerEnergyValue z.oldRows θ₀ i)))+_ = _
  simp_rw [eq]
  rfl

/-- Changing from the original held fiber to the nominated coordinate
frame preserves its entire zero equation, including the polynomial
coefficients. The same equivalence permits an image chart retaining the
first equations to land back in the original incidence. -/
theorem originalNominated_zero_iff (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (fr : Fr) (v : Ang) (l : Nrm x) (B : OldLine n → FourEnergy →ₗ[ℝ] Nrm x) (u : Pol)
    (sp : let y : Host := (extChartAt I₀ x x,v,s.val)
      Submodule.span ℝ (range fun i => fr i y) = (nativeIntegerHeldChart (I := I₀) (code := code) b x D raw z m ρ θ d ds δ C ε y).ker) :
    originalNominatedRead D raw z sf ds x s b fr v l (fun i => fourEnergyColumns (B i))+
      originalNominatedOffset x s c b fr v l u=0 ↔
      ∀ Q∈(Hold (x,(fun i => (v i : Real.Angle)),s)).ker,
        inner ℝ l (originalFourierResidual (I := I₀) D raw z sf ds x B (fun i => (v i : Real.Angle)) Q+
          angularPolynomialValue c u (fun i => (v i : Real.Angle)) Q)=0 := by
  let θ₀ i : Real.Angle := v i
  let y : Host := (extChartAt I₀ x x,v,s.val)
  let h := nativeIntegerHeldChart (I := I₀) (code := code) b x D raw z m ρ θ d ds δ C ε y
  let hx := mem_extChartAt_source (I := I₀) x
  let e := originalStressFrame (I := I₀) b x x hx
  let φ := ((innerSL ℝ l).toLinearMap.comp
    (originalFourierResidual (I := I₀) D raw z sf ds x B θ₀+(angularPolynomialValue c u θ₀).toLinearMap)).comp e.toLinearMap
  have span_eq : Submodule.span ℝ (range fun k => fr k y) = LinearMap.ker h.toLinearMap := sp
  have held (Q : Y₀) (j : Fin (D.beforePulse+1)) : h Q j=Hold (x,θ₀,s) (e Q) j :=
    nativeIntegerHeldChart_original (I := I₀) (code := code) b x D raw z m ρ θ d ds δ C ε hf hsol x hx v s Q j
  have col (k) :
      (originalNominatedRead D raw z sf ds x s b fr v l (fun i => fourEnergyColumns (B i))+
        originalNominatedOffset x s c b fr v l u) k=φ (fr k y) :=
    originalNominated_entry D raw z sf ds x s c b hf fr v l B u k
  constructor
  · intro he Q hQ
    have mono : LinearMap.ker h.toLinearMap ≤ φ.ker := by
      rw [← span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact (col k).symm.trans (congrFun he k)
    let t := e.symm Q
    have ht : t∈h.ker := by
      change h t=0
      apply PiLp.ext
      intro j
      change h t j=0
      rw [held]
      change Hold (x,θ₀,s) (e (e.symm Q)) j=0
      rw [e.apply_symm_apply]
      exact congrFun (show Hold (x,θ₀,s) Q=0 from hQ) j
    have zero := mono ht
    change inner ℝ l (originalFourierResidual (I := I₀) D raw z sf ds x B θ₀ (e t)+angularPolynomialValue c u θ₀ (e t))=0 at zero
    simpa only [t,e.apply_symm_apply] using zero
  · intro hold
    funext k
    rw [col]
    have mem : fr k y ∈ LinearMap.ker h.toLinearMap := by
      rw [← span_eq]
      exact Submodule.subset_span (mem_range_self k)
    have hk : e (fr k y)∈(Hold (x,θ₀,s)).ker := by
      change Hold (x,θ₀,s) (e (fr k y))=0
      funext j
      change Hold (x,θ₀,s) (e (fr k y)) j=0
      rw [← held]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin (D.beforePulse+1)) => v j)
        (show h (fr k y)=0 from mem)
    exact hold _ hk

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (O : Set X) (v : X → Fin (n/20) → ℝ) (l : X → normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
  (u : X → J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
  (fr : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n)
  (a : X → FourColumnFamily n (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))

/-- All variables of the enlarged side enter smoothly in angle lifts.
On the small side the same expression restricts along the zero polynomial. -/
theorem originalNominatedOffset_smooth (hv : ContDiffOn ℝ ∞ v O) (hl : ContDiffOn ℝ ∞ l O)
    (hu : ContDiffOn ℝ ∞ u O)
    (hfr : ∀ j,ContDiffOn ℝ ∞ (fun t => fr j (extChartAt I₀ x x,v t,s.val)) O) :
    ContDiffOn ℝ ∞ (fun t => originalNominatedOffset x s c b fr (v t) (l t) (u t)) O := by
  let e := originalStressFrame (I := I₀) b x x (mem_extChartAt_source (I := I₀) x)
  have hm : ContDiffOn ℝ ∞ (fun t => angularPolynomialValue c (u t) (fun i => (v t i : Real.Angle))) O := by
    apply ContDiffOn.sum
    intro j _
    exact ((realPolynomial_lift_smooth (c j)).comp_contDiffOn hv).smul ((contDiff_apply ℝ _ j).comp_contDiffOn hu)
  apply contDiffOn_pi.mpr
  intro k
  exact hl.inner ℝ (hm.clm_apply (e.contDiff.comp_contDiffOn (hfr k)))

theorem originalNominatedRead_smooth (hv : ContDiffOn ℝ ∞ v O) (hl : ContDiffOn ℝ ∞ l O)
    (ha : ContDiffOn ℝ ∞ a O)
    (hr : ∀ i,ContDiffOn ℝ ∞ (fun t => frameOptionalRow (I := I₀) D raw z sf ds b x fr i (extChartAt I₀ x x,v t,s.val)) O) :
    ContDiffOn ℝ ∞ (fun t => originalNominatedRead D raw z sf ds x s b fr (v t) (l t) (a t)) O :=
  smooth_columnFirstRead a _ l _ ha hr hl (fun i => (integerEnergyValue_lift_smooth z.oldRows i).comp_contDiffOn hv)

end Smooth
section OriginalCover

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Row" => frameOptionalRow (I := I₀) D raw z sf ds b x
local notation "Read" => originalNominatedRead (n := n) (M := M) (f := f) (lo := lo) (hi := hi) D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset (n := n) (M := M) (f := f) (lo := lo) (hi := hi) x s c b

/-- The actual enlarged first equation on the original kernel, with all
matrices recorded by their four columns. The zero polynomial gives the
same first equation on the small side. -/
def originalNominatedRoot (v : Ang) (l : Nrm x) (u : Pol) (a : HostCoeffs) : Prop :=
  ∀ Q∈(Hold (x,AngleLift v,s)).ker,inner ℝ l
    (originalFourierResidual (I := I₀) D raw z sf ds x (fun i => (energyColumnEquiv (V := Nrm x)).symm (a i)) (AngleLift v) Q+
      angularPolynomialValue c u (AngleLift v) Q)=0

theorem root_frame_iff (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) (fr : Fr) (v : Ang) (l : Nrm x) (u : Pol) (a : HostCoeffs)
    (ker : Submodule.span ℝ (range fun j => fr j (yAt v))=(nativeIntegerHeldChart (I := I₀) (code := code) b x D raw z m ρ θ d ds δ C ε (yAt v)).ker) :
    Read fr v l a+Offset fr v l u=0 ↔ originalNominatedRoot (n := n) (M := M) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c v l u a := by
  let B i := (energyColumnEquiv (V := Nrm x)).symm (a i)
  have hB : (fun i => fourEnergyColumns (B i))=a := funext fun i => (energyColumnEquiv (V := Nrm x)).apply_symm_apply (a i)
  have eq := originalNominated_zero_iff (n := n) (M := M) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b hf hsol fr v l B u ker
  rwa [hB] at eq

set_option maxHeartbeats 2000000 in
/-- A pair of roots for the original held kernel has a countable smooth
image cover. Every image consists of original first roots, including the
same polynomial at the retained mark. The mark space may use real lifts
for the two angles and normalized projective charts for the left lines. -/
theorem original_two_root_charts (hn : 100≤n) (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
    (κ : ℝ) (frames : NativeOptionalFramesOn (I := I₀) (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i)) (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (v₀ v₁ : X → Ang) (l₀ l₁ : X → Nrm x) (u : X → Pol)
    (hv₀ : ContDiff ℝ ∞ v₀) (hv₁ : ContDiff ℝ ∞ v₁) (hl₀ : ContDiff ℝ ∞ l₀) (hl₁ : ContDiff ℝ ∞ l₁)
    (hu : ContDiff ℝ ∞ u) (same : Bool) :
    let root := originalNominatedRoot (n := n) (M := M) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c
    let q := if same then 2*(n/20)+9 else 2*n-1
    let P : Set (HostCoeffs × X) := {a | (∀ i,‖a.1 i‖^2=(R i)^2) ∧
      (∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (a.1 i)).range) ∧ l₀ a.2≠0 ∧
      (if same then l₁ a.2=l₀ a.2 ∧ AngleLift (v₀ a.2)≠AngleLift (v₁ a.2) else l₁ a.2∉Submodule.span ℝ {l₀ a.2}) ∧
      root (v₀ a.2) (l₀ a.2) (u a.2) a.1 ∧ root (v₁ a.2) (l₁ a.2) (u a.2) a.1}
    ∃ (t : Set P),t.Countable ∧ ∃ (dim : t → ℕ) (W : ∀ i,Set (Fin (dim i) → ℝ)) (g : ∀ i,(Fin (dim i) → ℝ) → HostCoeffs × X),
      (∀ i,dim i+Fintype.card (OldLine n)+(2*n-1)+q≤Module.finrank ℝ HostCoeffs+Module.finrank ℝ X ∧ IsOpen (W i) ∧
        ContDiffOn ℝ ∞ (g i) (W i) ∧ ∀ a∈g i '' W i,(∀ j,‖a.1 j‖^2=(R j)^2) ∧ root (v₀ a.2) (l₀ a.2) (u a.2) a.1) ∧
      P⊆⋃ i,g i '' W i := by
  intro root q P
  let meet (v : X → Ang) (a : HostCoeffs × X) := yAt (v a.2)
  have meetSm (v : X → Ang) (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (meet v) :=
    contDiff_const.prodMk ((hv.comp contDiff_snd).prodMk contDiff_const)
  let rootFrame := root_frame_iff (n := n) (M := M) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b hf hsol
  have count : (31*n+9)/10≤(Finset.univ : Finset (OldLine n)).card := by
    simp only [Finset.card_univ,OldLine,Fintype.card_sum,Fintype.card_fin]
    omega
  have chart (a : P) : ∃ U : Set (HostCoeffs × X),IsOpen U ∧ a.val∈U ∧ ∃ (dim : ℕ) (W : Set (Fin dim → ℝ))
      (g : (Fin dim → ℝ) → HostCoeffs × X),
      dim+Fintype.card (OldLine n)+(2*n-1)+q≤Module.finrank ℝ HostCoeffs+Module.finrank ℝ X ∧ IsOpen W ∧ ContDiffOn ℝ ∞ g W ∧
      (∀ t∈g '' W,(∀ j,‖t.1 j‖^2=(R j)^2) ∧ root (v₀ t.2) (l₀ t.2) (u t.2) t.1) ∧ P∩U⊆g '' W := by
    let a₀ := a.val
    obtain ⟨energy,rank,hnz,test,first,second⟩ := a.property
    let B i := (energyColumnEquiv (V := Nrm x)).symm (a₀.1 i)
    have coeff : (fun i => fourEnergyColumns (B i))=a₀.1 := funext fun i => (energyColumnEquiv (V := Nrm x)).apply_symm_apply (a₀.1 i)
    let hx := mem_extChartAt_source (I := I₀) x
    obtain ⟨U₀,o₀,in₀,_,f₀,sm₀,ker₀,rows₀,_,sp₀,_,_,_⟩ := frames x x hx (v₀ a₀.2) s
    obtain ⟨U₁,o₁,in₁,_,f₁,sm₁,ker₁,rows₁,_,sp₁,_,_,small⟩ := frames x x hx (v₁ a₀.2) s
    let V := (meet v₀ ⁻¹' U₀) ∩ (meet v₁ ⁻¹' U₁)
    have op : IsOpen V := (o₀.preimage (meetSm v₀ hv₀).continuous).inter (o₁.preimage (meetSm v₁ hv₁).continuous)
    have inside : a₀∈V := ⟨in₀,in₁⟩
    let F (y : X) := Read f₀ (v₀ y) (l₀ y)
    let G (y : X) := Read f₁ (v₁ y) (l₁ y)
    let off (y : X) := Offset f₀ (v₀ y) (l₀ y) (u y)
    let add (y : X) := Offset f₁ (v₁ y) (l₁ y) (u y)
    have smooth (v : X → Ang) (l : X → Nrm x) (fr : Fr) (U : Set Host)
        (hv : ContDiff ℝ ∞ v) (hl : ContDiff ℝ ∞ l)
        (sm : ∀ j, ContDiffOn ℝ ∞ (fr j) U) (rd : ∀ i,ContDiffOn ℝ ∞ (Row fr i) U) (map : MapsTo (meet v) V U) :
        ContDiffOn ℝ ∞ (fun t : HostCoeffs × X => Read fr (v t.2) (l t.2) t.1+Offset fr (v t.2) (l t.2) (u t.2)) V := by
      apply ContDiffOn.add
      · exact originalNominatedRead_smooth D raw z sf ds x s b V _ _ fr _ (hv.comp contDiff_snd).contDiffOn
          (hl.comp contDiff_snd).contDiffOn contDiff_fst.contDiffOn (fun i => (rd i).comp (meetSm v hv).contDiffOn map)
      · exact originalNominatedOffset_smooth x s c b V _ _ _ fr (hv.comp contDiff_snd).contDiffOn
          (hl.comp contDiff_snd).contDiffOn (hu.comp contDiff_snd).contDiffOn (fun k => (sm k).comp (meetSm v hv).contDiffOn map)
    have hF := smooth v₀ l₀ f₀ U₀ hv₀ hl₀ sm₀ rows₀ (fun _ h => h.1)
    have hG := smooth v₁ l₁ f₁ U₁ hv₁ hl₁ sm₁ rows₁ (fun _ h => h.2)
    have one := (rootFrame f₀ (v₀ a₀.2) (l₀ a₀.2) (u a₀.2) a₀.1 (ker₀ _ in₀).2).mpr first
    have two := (rootFrame f₁ (v₁ a₀.2) (l₁ a₀.2) (u a₀.2) a₀.1 (ker₁ _ in₁).2).mpr second
    let row (i : OldLine n) : Module.Dual ℝ FC := (Row f₀ i (meet v₀ a₀)).toLinearMap
    let row' (i : OldLine n) : Module.Dual ℝ FC := (Row f₁ i (meet v₁ a₀)).toLinearMap
    have det₀ (y : FC) (hy : ∀ i, row i y=0) : y=0 :=
      detect_of_span row Finset.univ (sp₀ Finset.univ count) y (fun i => hy i.val)
    have det₁ (y : FC) (hy : ∀ i, row' i y=0) : y=0 :=
      detect_of_span row' Finset.univ (sp₁ Finset.univ count) y (fun i => hy i.val)
    have ranks := nominated_physical_chart_ranks (n := n) (V := Nrm x) (w := 2*n-1)
      z.oldRows z.primeTests B rank row row' det₀ det₁
      (2*(n/20)+9) (fun t ht => small t ht) (AngleLift (v₀ a₀.2)) (AngleLift (v₁ a₀.2)) (l₀ a₀.2) hnz
    let A := sphereSectionDerivative B (F a₀.2)
    let S := (sphereSectionDerivative B (G a₀.2)).domRestrict A.ker
    have lower : q≤Module.finrank ℝ S.range := by
      by_cases shared : same = true
      · have sharedMark : l₁ a₀.2=l₀ a₀.2 ∧ AngleLift (v₀ a₀.2)≠AngleLift (v₁ a₀.2) := by
          simpa only [if_pos shared] using test
        rw [show q = 2*(n/20)+9 from if_pos shared]
        change 2*(n/20)+9≤Module.finrank ℝ ((sphereSectionDerivative B
          (columnFirstRead row' (l₁ a₀.2) (integerEnergyValue z.oldRows (AngleLift (v₁ a₀.2))))).domRestrict A.ker).range
        rw [sharedMark.1]
        exact ranks.2.2.1 sharedMark.2
      · have independent : l₁ a₀.2∉Submodule.span ℝ {l₀ a₀.2} := by
          simpa only [if_neg shared] using test
        rw [show q = 2*n-1 from if_neg shared]
        exact (ranks.2.1 _ independent).ge
    obtain ⟨dim,U,W,g,paid,openU,member,sub,hW,hg,contains,image⟩ := nominated_second_local_chart R hR F G off add V op hF hG
      B a₀.2 (by rw [coeff]; exact inside) (fun i => by simpa only [congrFun coeff i] using energy i)
      (by rw [coeff]; exact one) (by rw [coeff]; exact two) ranks.1
    change dim + Fintype.card (OldLine n) + (2*n-1) + Module.finrank ℝ S.range =
      Module.finrank ℝ HostCoeffs + Module.finrank ℝ X at paid
    have bound := (Nat.add_le_add_left lower (dim + Fintype.card (OldLine n) + (2*n-1))).trans paid.le
    refine ⟨U,openU,by rw [coeff] at member; exact member,dim,W,g,bound,hW,hg,?_,?_⟩
    · intro t ht
      obtain ⟨inV,en,h⟩ := image t ht
      exact ⟨en,(rootFrame f₀ (v₀ t.2) (l₀ t.2) (u t.2) t.1 (ker₀ _ inV.1).2).mp h⟩
    · rintro t ⟨good,ht⟩
      obtain ⟨en,_,_,_,zero,zero'⟩ := good
      have inV := sub ht
      have z₀ := (rootFrame f₀ (v₀ t.2) (l₀ t.2) (u t.2) t.1 (ker₀ _ inV.1).2).mpr zero
      have z₁ := (rootFrame f₁ (v₁ t.2) (l₁ t.2) (u t.2) t.1 (ker₁ _ inV.2).2).mpr zero'
      apply contains
      refine ⟨ht,Prod.ext ?_ (Prod.ext z₀ z₁)⟩
      ext i
      change inner ℝ (t.1 i) (t.1 i)-(R i)^2=0
      rw [real_inner_self_eq_norm_sq,en i,sub_self]
  choose U hU ha dim W g paid hW hg hroot inside using chart
  have covers : P⊆⋃ i : P,U i := fun _ h => mem_iUnion.mpr ⟨⟨_,h⟩,ha ⟨_,h⟩⟩
  let euclid : (HostCoeffs × X) ≃L[ℝ] (Fin (Module.finrank ℝ (HostCoeffs × X)) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  letI : SecondCountableTopology (HostCoeffs × X) := euclid.toHomeomorph.secondCountableTopology
  obtain ⟨t,ht,cover⟩ := (HereditarilyLindelofSpace.isLindelof P).elim_countable_subcover U hU covers
  refine ⟨t,ht,fun i => dim i.val,fun i => W i.val,fun i => g i.val,fun i => ⟨paid _,hW _,hg _,hroot _⟩,?_⟩
  intro y hy
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (cover hy)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,inside i ⟨hy,mem⟩⟩

end OriginalCover

#print axioms originalNominated_zero_iff
#print axioms original_two_root_charts
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
