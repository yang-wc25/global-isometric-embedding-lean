import CriticalEmbedding.Coefficients.MarkedOrientationTransport
import CriticalEmbedding.Coefficients.NativeIncidenceNormal

/-!
# The signed coefficient of an original simple held root

A unit left representative gives coordinates on the equation fiber by
evaluation. The marked tangent is identified with the homogeneous tangent
modulo its actual radial line, using the same representative. Applying
these two changes of coordinates to the relative integral determinant
system gives the integral orientation of the original parameter normal.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.IncidenceOrientation

open Function Set Module
open scoped Classical

variable {U V X Y E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [AddCommGroup E] [Module ℝ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Independent coordinate changes of actual mark and equation spaces
act on the relative determinant group with both transition signs. -/
def relativeTransport (e : U ≃ₗ[ℝ] X) (d : V ≃ₗ[ℝ] Y) :
    RelativeLattice ι κ U V ≃+ RelativeLattice ι κ X Y where
  toFun := pull _ _ (fun a => (a.1.map e.symm,a.2.map d.symm)) (by
    intro a b
    unfold relativeSign
    simp only [basisSign_map])
  invFun := pull _ _ (fun a => (a.1.map e,a.2.map d)) (by
    intro a b
    unfold relativeSign
    simp only [basisSign_map])
  left_inv := by
    intro f
    apply Subtype.ext
    funext b
    apply congrArg f.val
    apply Prod.ext
    · exact DFunLike.ext _ _ fun j => e.symm_apply_apply (b.1 j)
    · exact DFunLike.ext _ _ fun j => d.symm_apply_apply (b.2 j)
  right_inv := by
    intro f
    apply Subtype.ext
    funext b
    apply congrArg f.val
    apply Prod.ext
    · exact DFunLike.ext _ _ fun j => e.apply_symm_apply (b.1 j)
    · exact DFunLike.ext _ _ fun j => d.apply_symm_apply (b.2 j)
  map_add' := by intro f g; rfl

/-- Evaluation on the unit point of a coordinatized line. -/
def lineEval (e : U ≃ₗ[ℝ] ℝ) : (U →ₗ[ℝ] X) ≃ₗ[ℝ] X where
  toFun F := F (e.symm 1)
  invFun x := e.toLinearMap.smulRight x
  left_inv := by
    intro F
    apply LinearMap.ext
    intro v
    change e v • F (e.symm 1)=F v
    rw [← map_smul]
    apply congrArg F
    apply e.injective
    rw [map_smul,e.apply_symm_apply,smul_eq_mul,mul_one]
  right_inv := by intro x; change e (e.symm 1) • x=x; rw [e.apply_symm_apply,one_smul]
  map_add' := by intro F G; rfl
  map_smul' := by intro t F; rfl

/-- The left lift determines a coordinate only on its actual recorded
line. Changing its sign consequently changes each scalar evaluation. -/
def lineCoordinate (L : Submodule ℝ E) (l : E) (nz : l≠0) (spans : L=Submodule.span ℝ {l}) :
    L ≃ₗ[ℝ] ℝ :=
  (LinearEquiv.ofEq L (Submodule.span ℝ {l}) spans).trans
    (LinearEquiv.coord ℝ E l nz)

private theorem line_mem (L : Submodule ℝ E) (l : E) (spans : L=Submodule.span ℝ {l}) : l∈L := by
  rw [spans]
  exact Submodule.mem_span_singleton_self _

theorem lineCoordinate_unit (L : Submodule ℝ E) (l : E) (nz : l≠0) (spans : L=Submodule.span ℝ {l}) :
    ((lineCoordinate L l nz spans).symm 1 : E)=l := by
  subst L
  change ((LinearEquiv.toSpanNonzeroSingleton ℝ E l nz 1 : Submodule.span ℝ {l}) : E)=l
  rw [LinearEquiv.toSpanNonzeroSingleton_one]

/-- Eliminate the radial component from the homogeneous mark without
choosing an orthogonal complement to the left line. -/
def modLine (L : Submodule ℝ E) : U×E →ₗ[ℝ] U×(E ⧸ L) :=
  LinearMap.prodMap LinearMap.id L.mkQ

theorem modLine_onto (L : Submodule ℝ E) : Surjective (modLine (U := U) L) := by
  rintro ⟨v,q⟩
  obtain ⟨e,rfl⟩ := L.mkQ_surjective q
  exact ⟨(v,e),rfl⟩

theorem modLine_ker (L : Submodule ℝ E) (l : E) (spans : L=Submodule.span ℝ {l}) :
    (modLine (U := U) L).ker=Submodule.span ℝ {((0:U),l)} := by
  ext v
  constructor
  · intro hv
    have hz : v.1=0 := congrArg Prod.fst (show modLine L v=0 from hv)
    have hl : L.mkQ v.2=0 := congrArg Prod.snd (show modLine L v=0 from hv)
    have hmem : v.2∈Submodule.span ℝ {l} := by
      rw [← spans]
      exact (Submodule.Quotient.mk_eq_zero L).mp hl
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hmem
    exact Submodule.mem_span_singleton.mpr ⟨t,Prod.ext ((smul_zero t).trans hz.symm) ht⟩
  · intro hv
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hv
    rw [← ht]
    change modLine L (t • ((0:U),l))=0
    rw [map_smul]
    have hl : L.mkQ l=0 := (Submodule.Quotient.mk_eq_zero L).mpr (line_mem L l spans)
    change t • ((0:U),L.mkQ l)=0
    rw [hl]
    exact smul_zero t

/-- Homogeneous mark tangent modulo the radial line, in projective
tangent coordinates supplied by exactly the chosen left representative. -/
def projectiveCoordinates (L : Submodule ℝ E) (l : E) (nz : l≠0) (spans : L=Submodule.span ℝ {l}) :
    (U × (L →ₗ[ℝ] (E ⧸ L))) ≃ₗ[ℝ] ((U×E) ⧸ Submodule.span ℝ {((0:U),l)}) :=
  let quotient : ((U×E) ⧸ Submodule.span ℝ {((0:U),l)}) ≃ₗ[ℝ] U×(E ⧸ L) :=
    (Submodule.quotEquivOfEq _ _ (modLine_ker (U := U) L l spans).symm).trans
      ((modLine (U := U) L).quotKerEquivOfSurjective (modLine_onto (U := U) L))
  ((LinearEquiv.refl ℝ U).prodCongr (lineEval (X := E ⧸ L) (lineCoordinate L l nz spans))).trans
    quotient.symm

/-- Equation coordinates evaluate a functional on the chosen left lift
and then on every member of the actual held basis. -/
def equationCoordinates {w : ℕ} (L : Submodule ℝ E) (l : E) (nz : l≠0)
    (spans : L=Submodule.span ℝ {l}) (b : Basis (Fin w) ℝ V) :
    (L →ₗ[ℝ] Module.Dual ℝ V) ≃ₗ[ℝ] (Fin w → ℝ) :=
  (lineEval (X := Module.Dual ℝ V) (lineCoordinate L l nz spans)).trans (b.constr ℝ).symm

@[simp] theorem equationCoordinates_apply {w : ℕ} (L : Submodule ℝ E) (l : E) (nz : l≠0)
    (spans : L=Submodule.span ℝ {l}) (b : Basis (Fin w) ℝ V)
    (F : L →ₗ[ℝ] Module.Dual ℝ V) (i : Fin w) :
    equationCoordinates L l nz spans b F i=F ⟨l,line_mem L l spans⟩ (b i) := by
  change (b.constr ℝ).symm (F ((lineCoordinate L l nz spans).symm 1)) i=_
  have h := DFunLike.congr_fun ((b.constr ℝ).apply_symm_apply (F ((lineCoordinate L l nz spans).symm 1))) (b i)
  rw [b.constr_basis] at h
  rw [h]
  apply congrArg (fun v : L => F v (b i))
  exact Subtype.ext (lineCoordinate_unit L l nz spans)

variable {P S : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup S] [Module ℝ S]

/-- The determinant lattice of the intrinsic pair of marked bundles
maps to the genuine parameter normal by the equation derivative. -/
def simpleRootCoefficient {w : ℕ} (L : Submodule ℝ E) (l : E) (nz : l≠0)
    (spans : L=Submodule.span ℝ {l}) (b : Basis (Fin w) ℝ V)
    (A : P →ₗ[ℝ] (Fin w → ℝ)) (B : U×E →ₗ[ℝ] (Fin w → ℝ))
    (onto : Surjective A) (simple : B.ker=Submodule.span ℝ {((0:U),l)})
    (z : Basis ι ℝ (U × (L →ₗ[ℝ] (E ⧸ L)))) (q : Basis κ ℝ ((Fin w → ℝ) ⧸ B.range)) :
    RelativeLattice ι κ (U × (L →ₗ[ℝ] (E ⧸ L))) (L →ₗ[ℝ] Module.Dual ℝ V) ≃+
      OrientationLattice κ (P ⧸ IncidenceNormal.projectedTangent A B) :=
  let T := projectiveCoordinates (U := U) L l nz spans
  let d : (L →ₗ[ℝ] Module.Dual ℝ V) ≃ₗ[ℝ] (Fin w → ℝ) := equationCoordinates L l nz spans b
  (relativeTransport (ι := ι) (κ := κ) (V := L →ₗ[ℝ] Module.Dual ℝ V) T d).trans
    (parameterCoefficient A B onto _ simple (z.map T) q)

/-- The signed relative normal comparison in the original marked
bundles is natural for the actual derivative of transverse inclusion. -/
theorem small_large_simpleRootCoefficient {w : ℕ} (L : Submodule ℝ E) (l : E) (nz : l≠0)
    (spans : L=Submodule.span ℝ {l}) (b : Basis (Fin w) ℝ V)
    (A : P →ₗ[ℝ] (Fin w → ℝ)) (B : U×E →ₗ[ℝ] (Fin w → ℝ)) (i : S →ₗ[ℝ] P)
    (onto : Surjective A) (small : Surjective (A.comp i))
    (simple : B.ker=Submodule.span ℝ {((0:U),l)})
    (z : Basis ι ℝ (U × (L →ₗ[ℝ] (E ⧸ L)))) (q : Basis κ ℝ ((Fin w → ℝ) ⧸ B.range))
    (f : RelativeLattice ι κ (U × (L →ₗ[ℝ] (E ⧸ L))) (L →ₗ[ℝ] Module.Dual ℝ V)) :
    transport (sliceEquiv A B i onto small)
      (simpleRootCoefficient L l nz spans b (A.comp i) B small simple z q f)=
      simpleRootCoefficient L l nz spans b A B onto simple z q f :=
  let T := projectiveCoordinates (U := U) L l nz spans
  let d : (L →ₗ[ℝ] Module.Dual ℝ V) ≃ₗ[ℝ] (Fin w → ℝ) := equationCoordinates L l nz spans b
  let coeff : RelativeLattice ι κ ((U×E) ⧸ Submodule.span ℝ {((0:U),l)}) (Fin w → ℝ) :=
    relativeTransport (ι := ι) (κ := κ) (V := L →ₗ[ℝ] Module.Dual ℝ V) T d f
  slice_parameterCoefficient A B i onto small _ simple (z.map T) q coeff

end CriticalEmbedding.Coefficients.IncidenceOrientation

namespace CriticalEmbedding.Coefficients.IncidenceOrientation

open Function Set Module

/-- Transfer a given full kernel frame to the original stress submodule,
preserving the names of all the frame vectors. -/
def materialBasis {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    {w : ℕ} (K : Submodule ℝ U) (K' : Submodule ℝ V) (e : U ≃ₗ[ℝ] V)
    (eqn : ∀ v,v∈K ↔ e v∈K') (v : Fin w → U)
    (li : LinearIndependent ℝ v) (sp : Submodule.span ℝ (range v)=K) : Basis (Fin w) ℝ K' :=
  let line : K →ₗ[ℝ] K' := (e.toLinearMap.comp K.subtype).codRestrict K' (fun h => (eqn _).mp h.property)
  let inv : Bijective line :=
    ⟨fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)),fun k => by
      have hm : e.symm k.val∈K := (eqn _).mpr (by rw [e.apply_symm_apply]; exact k.property)
      exact ⟨⟨e.symm k.val,hm⟩,Subtype.ext (e.apply_symm_apply _)⟩⟩
  ((Basis.span li).map (LinearEquiv.ofEq _ _ sp)).map (LinearEquiv.ofBijective line inv)

theorem materialBasis_apply {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    {w : ℕ} (K : Submodule ℝ U) (K' : Submodule ℝ V) (e : U ≃ₗ[ℝ] V)
    (eqn : ∀ v,v∈K ↔ e v∈K') (v : Fin w → U)
    (li : LinearIndependent ℝ v) (sp : Submodule.span ℝ (range v)=K) (i : Fin w) :
    (materialBasis K K' e eqn v li sp i : V)=e (v i) := by
  change e (Basis.span li i : U)=e (v i)
  exact congrArg e (Basis.coe_span_apply li i)

end CriticalEmbedding.Coefficients.IncidenceOrientation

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

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (x : M)
  (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ}
  (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (pulse : Icc lo hi)

local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (y : M) (i : Fin (D.beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw i y
local notation "Hold" => originalIntegerHeld (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "K" => (fun v : AngularPolynomial.Torus (n/20) =>
  (LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,v,pulse))) : Submodule ℝ (Old x)))

set_option maxHeartbeats 3000000 in
/-- For a unit projective mark at an original simple zero, the actual
C05 frame produces a basis of the physical held kernel and an equivalence
from the marked integral lattice to the parameter normal lattice of rank
n+1-floor(n/20). The chart vectors and physical basis elements agree
individually. -/
theorem NativeOptionalFramesOn.simple_root_orientation (hn : 100≤n)
    (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
    (frames : NativeOptionalFramesOn
      (E := CriticalEmbedding.E n) (H := CriticalEmbedding.E n) (I := Iₘ)
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (D := D) (metric := g) (code := code)
      raw z sf ds b m ρ θ d lo hi δ C ε η)
    (hraw : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (solvedScalarFamily layout ds base ε))
    (a : Par) (α : Ang) (l : Equatorial.UnitLeft (Nrm x))
    (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (root : fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a (α,l))
    (simple : ∀ v : Ang×Nrm x,
      heldRootDirection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
        seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a (α,l) v →
      v.1=0 ∧ v.2∈Submodule.span ℝ {(l:Nrm x)}) :
    let «ω» : AngularPolynomial.Torus (n/20) := fun i => (α i : Real.Angle)
    let mark := Equatorial.markOf (n := n) (E := Nrm x) z.oldRows «ω» l
    let T := Equatorial.tangentFiber (n := n) (E := Nrm x) z.oldRows mark
    let y : Host := (extChartAt Iₘ x x,α,pulse.val)
    ∃ fr : Fin (2*n-1) → Host → StressCoordinateModel n,
      ∃ bW : Basis (Fin (2*n-1)) ℝ (K «ω»),
      (∀ i,(bW i : Old x)=originalStressFrame (I := Iₘ) b x x (mem_extChartAt_source (I := Iₘ) x) (fr i y)) ∧
      let A := originalParameterDerivative (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        seed x D raw z sf ds b lo hi pulse a fr (α,l)
      let B := originalMarkDerivative (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        seed x D raw z sf ds b lo hi pulse a fr (α,l)
      Surjective A ∧ B.ker=Submodule.span ℝ {((0:Ang),(l:Nrm x))} ∧
        Nonempty (Equatorial.markOrientation (n := n) (E := Nrm x) (V := Old x)
          z.oldRows K (Fin (Module.finrank ℝ T)) (Fin (n+1-n/20)) mark
          ≃+ OrientationLattice (Fin (n+1-n/20)) (Par ⧸ IncidenceNormal.projectedTangent A B)) := by
  intro «ω» mark T y
  let hx := mem_extChartAt_source (I := Iₘ) x
  let e : StressCoordinateModel n ≃ₗ[ℝ] Old x :=
    (originalStressFrame (I := Iₘ) b x x hx).toLinearEquiv
  let H : StressCoordinateModel n →L[ℝ] EuclideanSpace ℝ (Fin (D.beforePulse+1)) :=
    nativeIntegerHeldChart (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (code := code) b x D raw z m ρ θ d ds δ C ε y
  obtain ⟨U,ho,hy,_,fr,hs,ker,hr,_,span,_,_,_⟩ := frames x x hx α pulse
  have eqn (Q : StressCoordinateModel n) : Q∈H.ker ↔ e Q∈K «ω» := by
    have coord (j : Fin (D.beforePulse+1)) : H Q j = Hold (x,«ω»,pulse) (e Q) j :=
      nativeIntegerHeldChart_original
        (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
        b x D raw z m ρ θ d ds δ C ε hraw hsol x hx α pulse Q j
    constructor
    · intro h
      change Hold (x,«ω»,pulse) (e Q)=0
      funext j
      exact (coord j).symm.trans (congrArg (fun u : EuclideanSpace ℝ (Fin (D.beforePulse+1)) => u j) (show H Q=0 from h))
    · intro h
      change H Q=0
      apply PiLp.ext
      intro j
      exact (coord j).trans (congrFun (show Hold (x,«ω»,pulse) (e Q)=0 from h) j)
  let bW := materialBasis H.ker (K «ω») e eqn (fun i => fr i y) (ker y hy).1 (ker y hy).2
  refine ⟨fr,bW,(fun i => materialBasis_apply H.ker (K «ω») e eqn
    (fun k => fr k y) (ker y hy).1 (ker y hy).2 i),?_⟩
  intro A B
  have count : (31*n+9)/10≤(Finset.univ : Finset (OldLine n)).card := by
    simp only [Finset.card_univ,OldLine,RetainedOldLineName,Fintype.card_sum,Fintype.card_fin]
    omega
  have detect (w : Frm) (h : ∀ i,frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i y w=0) : w=0 :=
    detect_of_span (fun i => (frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i y).toLinearMap)
      Finset.univ (span _ count) w (fun i => h i.val)
  have nz := Equatorial.left_ne_zero l
  have onto : Surjective A := originalParameterDerivative_onto
    (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    seed x D raw z sf ds b lo hi pulse a fr (α,l) nz rank detect
  have kerB : B.ker=Submodule.span ℝ {((0:Ang),(l:Nrm x))} := originalMarkDerivative_ker
    (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse
    a (α,l) root simple U ho fr hs hy ker hr
  have hdim : Module.finrank ℝ (Par ⧸ IncidenceNormal.projectedTangent A B)=n+1-n/20 :=
    original_incidence_normal_dimension
    (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse
    (by omega) hiRef a (α,l) nz rank root simple U ho fr hs hy ker hr detect
  have dimQ : Module.finrank ℝ (Frm ⧸ B.range)=n+1-n/20 :=
    (IncidenceNormal.normalEquiv A B onto).finrank_eq.symm.trans hdim
  let q := (Module.finBasis ℝ (Frm ⧸ B.range)).reindex (finCongr dimQ)
  exact ⟨onto,kerB,⟨simpleRootCoefficient
    (U := Ang) (E := Nrm x) (V := K «ω») (P := Par) (w := 2*n-1)
    (ι := Fin (Module.finrank ℝ T)) (κ := Fin (n+1-n/20))
    (Equatorial.markLine z.oldRows mark) (l:Nrm x) nz
    (Equatorial.markLine_record z.oldRows «ω» l) bW A B onto kerB (Module.finBasis ℝ T) q⟩⟩

#print axioms NativeOptionalFramesOn.simple_root_orientation
#print axioms IncidenceOrientation.small_large_simpleRootCoefficient

end CriticalEmbedding.Coefficients.FlagStarRows
