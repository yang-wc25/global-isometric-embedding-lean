import CriticalEmbedding.Coefficients.OriginalChainAvoidance
import CriticalEmbedding.Coefficients.NativeMarkOrientationCover
import CriticalEmbedding.Coefficients.EquatorialMarkedHomology
import Mathlib.Topology.Homotopy.Lifting

/-! Transport of primitive orientation generators during relative
general position. Lifts are formed from the same base tracks, and
uniqueness gives both face compatibility and deck equivariance. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.ColorCarrier.SingularCone

open Function Set
open scoped Classical Topology

variable {X X' Y B O : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace O]
variable (m : C(Y,B)) (π : C(O,B))

abbrev MarkFiber := {p : Y×O // m p.1=π p.2}

def baseMap : C(MarkFiber m π,Y) := ⟨fun p => p.val.1,continuous_fst.comp continuous_subtype_val⟩
def sheetMap : C(MarkFiber m π,O) := ⟨fun p => p.val.2,continuous_snd.comp continuous_subtype_val⟩

def sheetAction (δ : C(O,O)) (overBase : ∀ o,π (δ o)=π o) : C(MarkFiber m π,MarkFiber m π) :=
  ⟨fun p => ⟨(p.val.1,δ p.val.2),p.property.trans (overBase _).symm⟩,
    ((baseMap m π).continuous.prodMk (δ.continuous.comp (sheetMap m π).continuous)).subtype_mk _⟩

variable (cov : IsCoveringMap π)

include cov in
private theorem unique_sheet_path (a b : C(unitInterval,O)) (same : ∀ t,π (a t)=π (b t))
    (initial : a 0=b 0) (t : unitInterval) : a t=b t :=
  congrFun (cov.eq_of_comp_eq a.continuous b.continuous (funext same) 0 initial) t

/-- Transport along the actual marking projection, with the initial
orientation generator specified separately on each point of the test. -/
def liftMarkedTrack (H : C(unitInterval×X,Y)) (F : C(X,MarkFiber m π))
    (initial : ∀ x,H (0,x)=(F x).val.1) : C(unitInterval×X,MarkFiber m π) := by
  let zero (x : X) : (m.comp H) (0,x)=π (((sheetMap m π).comp F) x) :=
    (congrArg m (initial x)).trans (F x).property
  let upstairs := cov.liftHomotopy (m.comp H) ((sheetMap m π).comp F) zero
  have proj : π ∘ upstairs=m.comp H := cov.liftHomotopy_lifts (m.comp H) ((sheetMap m π).comp F) zero
  exact ⟨fun q => ⟨(H q,upstairs q),(congrFun proj q).symm⟩,(H.continuous.prodMk upstairs.continuous).subtype_mk _⟩

theorem liftMarkedTrack_base (H : C(unitInterval×X,Y)) (F : C(X,MarkFiber m π))
    (initial : ∀ x,H (0,x)=(F x).val.1) (q) :
    (liftMarkedTrack m π cov H F initial q).val.1=H q := rfl

theorem liftMarkedTrack_zero (H : C(unitInterval×X,Y)) (F : C(X,MarkFiber m π))
    (initial : ∀ x,H (0,x)=(F x).val.1) (x) : liftMarkedTrack m π cov H F initial (0,x)=F x := by
  apply Subtype.ext
  exact Prod.ext (initial x) (cov.liftHomotopy_zero (m.comp H) ((sheetMap m π).comp F) _ x)

include cov in
theorem track_agrees (H H' : C(unitInterval×X,MarkFiber m π)) (x : X)
    (base : ∀ t,(H (t,x)).val.1=(H' (t,x)).val.1) (init : H (0,x)=H' (0,x)) (t) :
    H (t,x)=H' (t,x) := by
  let bar : C(unitInterval,unitInterval×X) := ⟨fun s => (s,x),continuous_id.prodMk continuous_const⟩
  let a := ((sheetMap m π).comp H).comp bar
  let b := ((sheetMap m π).comp H').comp bar
  have same (s) : π (a s)=π (b s) := (H (s,x)).property.symm.trans
    ((congrArg m (base s)).trans (H' (s,x)).property)
  exact Subtype.ext (Prod.ext (base t) (unique_sheet_path π cov a b same (congrArg (sheetMap m π) init) t))

/-- A face inclusion, a common face parameterization, or any other
common test map gives the restriction of the very same lifted track. -/
theorem liftMarkedTrack_precomp (H : C(unitInterval×X,Y)) (F : C(X,MarkFiber m π))
    (initial : ∀ x,H (0,x)=(F x).val.1) (a : C(X',X)) :
    let P : C(unitInterval×X',unitInterval×X) := ⟨fun q => (q.1,a q.2),
      continuous_fst.prodMk (a.continuous.comp continuous_snd)⟩
    (liftMarkedTrack m π cov H F initial).comp P=
      liftMarkedTrack m π cov (H.comp P) (F.comp a) (fun x => initial (a x)) := by
  intro P
  ext1 q
  exact track_agrees m π cov ((liftMarkedTrack m π cov H F initial).comp P)
    (liftMarkedTrack m π cov (H.comp P) (F.comp a) (fun x => initial (a x))) q.2 (fun _ => rfl)
    ((liftMarkedTrack_zero m π cov H F initial (a q.2)).trans
      (liftMarkedTrack_zero m π cov (H.comp P) (F.comp a) (fun x => initial (a x)) q.2).symm) q.1

/-- Transporting the opposite generator negates the transported
generator at every time, including on already prescribed faces. -/
theorem liftMarkedTrack_deck (H : C(unitInterval×X,Y)) (F : C(X,MarkFiber m π))
    (initial : ∀ x,H (0,x)=(F x).val.1) (δ : C(O,O)) (overBase : ∀ o,π (δ o)=π o) :
    (sheetAction m π δ overBase).comp (liftMarkedTrack m π cov H F initial)=
      liftMarkedTrack m π cov H ((sheetAction m π δ overBase).comp F) initial := by
  ext1 q
  exact track_agrees m π cov ((sheetAction m π δ overBase).comp (liftMarkedTrack m π cov H F initial))
    (liftMarkedTrack m π cov H ((sheetAction m π δ overBase).comp F) initial) q.2 (fun _ => rfl)
    ((congrArg (sheetAction m π δ overBase) (liftMarkedTrack_zero m π cov H F initial q.2)).trans
      (liftMarkedTrack_zero m π cov H ((sheetAction m π δ overBase).comp F) initial q.2).symm) q.1

include cov in
/-- A relative removal in the base lifts relative to the whole same
boundary, without requiring the boundary to be connected or nonempty. -/
theorem simplexRemoval_markFiber {S : Set Y} {b : ℕ} (remove : SimplexRemoval S b) :
    SimplexRemoval ((baseMap m π) ⁻¹' S) b := by
  intro d dim F clean
  let f := (baseMap m π).comp F
  obtain ⟨g,⟨H⟩,done⟩ := remove d dim f clean
  let P := liftMarkedTrack m π cov H.toHomotopy.toContinuousMap F H.apply_zero
  let last : C(Dom (d+1),MarkFiber m π) := ⟨fun x => P (1,x),P.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let fixed : C(unitInterval×Dom (d+1),MarkFiber m π) := ⟨fun q => F q.2,F.continuous.comp continuous_snd⟩
  have start := liftMarkedTrack_zero m π cov H.toHomotopy.toContinuousMap F H.apply_zero
  have holds (t) (x : Dom (d+1)) (hx : x∈boundarySet d) : P (t,x)=F x :=
    track_agrees m π cov P fixed x (fun u => H.eq_fst u hx) (start x) t
  refine ⟨last,⟨{
    toContinuousMap := P
    map_zero_left := start
    map_one_left := fun _ => rfl
    prop' := holds
  }⟩,?_⟩
  intro x
  change H (1,x)∉S
  rw [H.apply_one]
  exact done x

/-- Impose a restriction on the base either before or after marking
pullback, with the same two topological sheets. -/
def restrictMarkFiber (U : Set Y) :
    {v : MarkFiber m π // v.val.1∈U} ≃ₜ MarkFiber (⟨fun x : U => m x.val,m.continuous.comp continuous_subtype_val⟩) π where
  toFun x := ⟨(⟨x.val.val.1,x.property⟩,x.val.val.2),x.val.property⟩
  invFun x := ⟨⟨(x.val.1.val,x.val.2),x.property⟩,x.val.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

theorem simplexRemoval_under_homeomorph {Y' : Type*} [TopologicalSpace Y'] {S : Set Y} {b : ℕ}
    (remove : SimplexRemoval S b) (h : Y' ≃ₜ Y) : SimplexRemoval (h ⁻¹' S) b := by
  intro k hk F clean
  obtain ⟨g,⟨H⟩,done⟩ := remove k hk ((_root_.toContinuousMap h).comp F) clean
  let last := (_root_.toContinuousMap h.symm).comp g
  let path := (_root_.toContinuousMap h.symm).comp H.toHomotopy.toContinuousMap
  refine ⟨last,⟨{
    toContinuousMap := path
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_
    prop' := fun t x hx => ?_
  }⟩,fun x => ?_⟩
  · exact (congrArg h.symm (H.apply_zero x)).trans (h.symm_apply_apply _)
  · exact congrArg h.symm (H.apply_one x)
  · exact (congrArg h.symm (H.eq_fst t hx)).trans (h.symm_apply_apply _)
  · change h (h.symm (g x))∉S
    rw [h.apply_symm_apply]
    exact done x

#print axioms liftMarkedTrack_precomp
#print axioms liftMarkedTrack_deck
#print axioms simplexRemoval_markFiber

end CriticalEmbedding.Coefficients.ColorCarrier.SingularCone

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ClosedIncidence
open ColorCarrier.SingularCone SingularSubdivision
open scoped ContDiff Topology BigOperators Classical InnerProductSpace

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

private theorem pullback_removals_of_base
    {n : ℕ} {E V J O : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype J] [TopologicalSpace O]
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (kernel : Torus (n/20) → Submodule ℝ V) (row : Torus (n/20) → OldLine n → V →L[ℝ] ℝ)
    (c : J → Frequency (n/20) →₀ ℂ) (radius : OldLine n → ℝ)
    («π» : C(O, ProjectiveMark (E := E) A)) (cov : IsCoveringMap «π»)
    (BadSet : Set ((OldLine n → EnergyColumnSpace E) × (J → V →L[ℝ] E))) (bJ : ℕ)
    (smallBase : SimplexRemoval
      {p : {y : NonpolarIncidence (E := E) A kernel row c radius // y.val.2.2 = 0} |
        (p.val.val.2.1, p.val.val.2.2) ∈ BadSet} bJ)
    (largeBase : SimplexRemoval
      {p : NonpolarIncidence (E := E) A kernel row c radius |
        (p.val.2.1, p.val.2.2) ∈ BadSet} bJ) :
    let large := MarkedPullback (E := E) A kernel row c radius «π»
    let small := {u : large // u.val.1.val.2.2 = 0}
    SimplexRemoval {u : small | (u.val.val.1.val.2.1, u.val.val.1.val.2.2) ∈ BadSet} bJ ∧
      SimplexRemoval {u : large | (u.val.1.val.2.1, u.val.1.val.2.2) ∈ BadSet} bJ := by
  intro large small
  let Inc := NonpolarIncidence (E := E) A kernel row c radius
  let U : Set Inc := {u | u.val.2.2 = 0}
  let mark : C(Inc, ProjectiveMark (E := E) A) := ⟨fun u => u.val.1, continuous_fst.comp continuous_subtype_val⟩
  let smallMark : C(U, ProjectiveMark (E := E) A) := ⟨fun u => mark u.val, mark.continuous.comp continuous_subtype_val⟩
  have smallLift := simplexRemoval_markFiber smallMark «π» cov smallBase
  have largeLift := simplexRemoval_markFiber mark «π» cov largeBase
  exact ⟨simplexRemoval_under_homeomorph smallLift (restrictMarkFiber mark «π» U), largeLift⟩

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

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => (fun a : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → Old x →L[ℝ] Nrm x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Row" => frameOptionalRow «D» raw z sf ds b x
local notation "Read" => originalNominatedRead «D» raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c

variable (R : OldLine n → ℝ)
local notation "SphereFam" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Marks" => ProjectiveMark (E := Nrm x) z.oldRows
local notation "RootAt" => fullEnergyMarkedRoot (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "EnergyInc" => NonpolarIncidence (E := Nrm x) z.oldRows K Rows c R
local notation "SmallInc" => {y : EnergyInc // y.val.2.2=0}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable (pol : P →L[ℝ] (J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ]
  normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))
local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)
local notation "Pzero" => (Fin 0 → ℝ)
local notation "Zer" => (0 : Pzero →L[ℝ] Pol)
local notation "BadPol" => exceptionalOriginalSet (n := n) (M := M) (f := f) (lo := lo) (hi := hi) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R IdP

/-- The orientation system of the *original* held equations and mark
tangent, chosen before deletion, supports the same relative removal
and transport on both the small and enlarged marked spaces. -/
theorem original_orientation_pullback_removals
    (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols) :
    let T := NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) x «D» raw z m ρ sf θ d ds b metric lo hi ε δ C code s
      hn inj κ frames hf hsol
    let «π» : C(T.Total,Marks) := ⟨T.proj,T.isCoveringMap.continuous⟩
    let large := MarkedPullback z.oldRows K Rows c R «π»
    let small := {u : large // u.val.1.val.2.2 = 0}
    let bJ := n+6-(n+1-n/20)
    SimplexRemoval {u : small | (u.val.val.1.val.2.1,u.val.val.1.val.2.2)∈BadPol} bJ ∧
      SimplexRemoval {u : large | (u.val.1.val.2.1,u.val.1.val.2.2)∈BadPol} bJ := by
  intro T «π» large small bJ
  have hFour := original_four_simplex_removals (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
    metric hn inj κ frames hR hf hsol
  exact pullback_removals_of_base (E := Nrm x) (V := Old x) (J := J)
    z.oldRows K Rows c R «π» T.isCoveringMap BadPol bJ hFour.2.2.1 hFour.2.2.2

#print axioms original_orientation_pullback_removals

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
