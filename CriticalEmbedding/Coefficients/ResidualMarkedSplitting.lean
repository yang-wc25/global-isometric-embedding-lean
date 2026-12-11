import CriticalEmbedding.Coefficients.NormalHomologyCostalk
import CriticalEmbedding.Coefficients.NativeOrientationComparison

/-!
# The marked derivative and the true residual normal

If the chosen reading composed with the mark derivative is invertible,
the equation space splits into the actual mark-derivative image and the
fixed residual kernel. The exact equation on the implicit graph shows
that the derivative of the parameter equations modulo the mark image
is the original residual derivative. The resulting determinant map
identifies the marked coefficient with the integral relative costalk.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.ResidualMarkedSplitting

open Set Function Filter Module IncidenceOrientation FlagStarRows
open FlagStarRows.ClosedIncidence NormalHomologyCostalk
open scoped Classical Topology ContDiff

section Algebra

variable {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

variable (T : Y →L[ℝ] Z) (B : Z →L[ℝ] Y)

def sumMap : (Z×T.ker) →L[ℝ] Y := B.coprod T.ker.subtypeL

theorem sum_bijective (invert : Bijective (T.comp B)) : Bijective (sumMap T B) := by
  constructor
  · intro u v eq
    have read (q : Z×T.ker) : T (sumMap T B q)=T (B q.1) := by
      change T (B q.1+q.2.val)=_
      rw [map_add,show T q.2.val=0 from q.2.property,add_zero]
    have first : u.1=v.1 := invert.1 ((read u).symm.trans ((congrArg T eq).trans (read v)))
    refine Prod.ext first (Subtype.ext ?_)
    change B u.1+u.2.val=B v.1+v.2.val at eq
    rw [first] at eq
    exact add_left_cancel eq
  · intro y
    obtain ⟨z,hz⟩ := invert.2 (T y)
    change T (B z)=T y at hz
    have mem : y-B z∈T.ker := by change T (y-B z)=0; rw [map_sub,hz,sub_self]
    refine ⟨(z,⟨y-B z,mem⟩),?_⟩
    change B z+(y-B z)=y
    abel

def sumEquiv (invert : Bijective (T.comp B)) : (Z×T.ker) ≃L[ℝ] Y :=
  (LinearEquiv.ofBijective (sumMap T B).toLinearMap (sum_bijective T B invert)).toContinuousLinearEquiv

def normalComponent (invert : Bijective (T.comp B)) : Y →L[ℝ] T.ker :=
  (ContinuousLinearMap.snd ℝ Z T.ker).comp (sumEquiv T B invert).symm.toContinuousLinearMap

theorem normalComponent_B (invert : Bijective (T.comp B)) (z : Z) : normalComponent T B invert (B z)=0 := by
  let e := sumEquiv T B invert
  have eq : e (z,0)=B z := add_zero _
  exact congrArg Prod.snd ((congrArg e.symm eq).symm.trans (e.symm_apply_apply _))

theorem normalComponent_kernel (invert : Bijective (T.comp B)) (r : T.ker) :
    normalComponent T B invert r.val=r := by
  let e := sumEquiv T B invert
  have eq : e (0,r)=r.val := by change B 0+r.val=r.val; rw [map_zero,zero_add]
  exact congrArg Prod.snd ((congrArg e.symm eq).symm.trans (e.symm_apply_apply _))

theorem normalComponent_decompose (invert : Bijective (T.comp B)) (y : Y) :
    y-(normalComponent T B invert y).val∈B.toLinearMap.range := by
  let e := sumEquiv T B invert
  let q := e.symm y
  have h : B q.1+q.2.val=y := e.apply_symm_apply y
  exact ⟨q.1,eq_sub_of_add_eq h⟩

def lift (invert : Bijective (T.comp B)) : (Y ⧸ B.toLinearMap.range) →ₗ[ℝ] T.ker :=
  B.toLinearMap.range.liftQ (normalComponent T B invert).toLinearMap (by
    rintro _ ⟨v,rfl⟩
    exact normalComponent_B T B invert v)

def trueQuotient (invert : Bijective (T.comp B)) : (Y ⧸ B.toLinearMap.range) ≃ₗ[ℝ] T.ker where
  toLinearMap := lift T B invert
  invFun := fun r => B.toLinearMap.range.mkQ r.val
  right_inv := normalComponent_kernel T B invert
  left_inv := by
    intro q
    obtain ⟨y,rfl⟩ := B.toLinearMap.range.mkQ_surjective q
    change B.toLinearMap.range.mkQ (normalComponent T B invert y).val = B.toLinearMap.range.mkQ y
    symm
    exact (Submodule.Quotient.eq B.toLinearMap.range).mpr (normalComponent_decompose T B invert y)

theorem mark_injective (invert : Bijective (T.comp B)) : Injective B := fun _ _ h => invert.1 (congrArg T h)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Covariant determinant identification with the actual fixed kernel,
also when the chosen mark and quotient frames have opposite signs. -/
def determinant (invert : Bijective (T.comp B)) (z : Basis ι ℝ Z) (q : Basis κ ℝ T.ker) :
    RelativeLattice ι κ Z Y ≃+ OrientationLattice κ T.ker :=
  let e := trueQuotient T B invert
  let f := LinearEquiv.ofInjective B.toLinearMap (mark_injective T B invert)
  (quotientCoefficientEquiv B.toLinearMap.range f z (q.map e.symm)).trans (transport e)

theorem determinant_independent (invert : Bijective (T.comp B)) (z z' : Basis ι ℝ Z) (q q' : Basis κ ℝ T.ker) :
    determinant T B invert z q=determinant T B invert z' q' := by
  let e := trueQuotient T B invert
  let f := LinearEquiv.ofInjective B.toLinearMap (mark_injective T B invert)
  exact congrArg
    (fun h : RelativeLattice ι κ Z Y ≃+ OrientationLattice κ (Y ⧸ B.toLinearMap.range) =>
      h.trans (transport e))
    (quotientCoefficientEquiv_independent B.toLinearMap.range f z z' (q.map e.symm) (q'.map e.symm))

end Algebra

section Graph

variable {P Z Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

variable (S : P×Z → Y) (m : P → Z) (T : Y →L[ℝ] Z) (F : P → T.ker) (a : P)
local notation "A₀" => fderiv ℝ (fun p => S (p,m a)) a
local notation "B₀" => fderiv ℝ (fun z => S (a,z)) (m a)

theorem equation_derivative (sm : DifferentiableAt ℝ S (a,m a)) (dm : DifferentiableAt ℝ m a)
    (df : DifferentiableAt ℝ F a) (eqn : (fun p => (F p).val) =ᶠ[𝓝 a] (fun p => S (p,m p))) (v : P) :
    (fderiv ℝ F a v).val=A₀ v+B₀ (fderiv ℝ m a v) := by
  let L := fderiv ℝ S (a,m a)
  let hor : P → P×Z := fun p => (p,m a)
  let vert : Z → P×Z := fun z => (a,z)
  have dh : HasFDerivAt hor (ContinuousLinearMap.inl ℝ P Z) a :=
    hasFDerivAt_prodMk_left (𝕜 := ℝ) a (m a)
  have dv : HasFDerivAt vert (ContinuousLinearMap.inr ℝ P Z) (m a) :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) a (m a)
  have sh : HasFDerivAt S L (hor a) := sm.hasFDerivAt
  have sv : HasFDerivAt S L (vert (m a)) := sm.hasFDerivAt
  have partial₁ : A₀ = L.comp (ContinuousLinearMap.inl ℝ P Z) := (sh.comp a dh).fderiv
  have partial₂ : B₀ = L.comp (ContinuousLinearMap.inr ℝ P Z) := (sv.comp (m a) dv).fderiv
  let graphMap : P → P×Z := fun p => (p,m p)
  have atGraph : HasFDerivAt S L (graphMap a) := sm.hasFDerivAt
  have dg : HasFDerivAt graphMap ((ContinuousLinearMap.id ℝ P).prod (fderiv ℝ m a)) a :=
    (hasFDerivAt_id a).prodMk dm.hasFDerivAt
  have graph := atGraph.comp a dg
  have read := T.ker.subtypeL.hasFDerivAt.comp a df.hasFDerivAt
  have same := read.unique (graph.congr_of_eventuallyEq eqn)
  have values := DFunLike.congr_fun same v
  change (fderiv ℝ F a v).val=L (v,fderiv ℝ m a v) at values
  rw [partial₁,partial₂]
  change (fderiv ℝ F a v).val=L (v,0)+L (0,fderiv ℝ m a v)
  rw [← map_add]
  simpa using values

theorem residual_on_quotient (sm : DifferentiableAt ℝ S (a,m a)) (dm : DifferentiableAt ℝ m a)
    (df : DifferentiableAt ℝ F a) (eqn : (fun p => (F p).val) =ᶠ[𝓝 a] (fun p => S (p,m p)))
    (inv : Bijective (T.comp B₀)) (v : P) :
    trueQuotient T B₀ inv ((B₀).toLinearMap.range.mkQ (A₀ v))=fderiv ℝ F a v := by
  have h := congrArg (normalComponent T B₀ inv) (equation_derivative
    (S := S) (m := m) (T := T) (F := F) (a := a) sm dm df eqn v)
  rw [map_add,normalComponent_B,add_zero,normalComponent_kernel] at h
  exact h.symm

/-- The actual residual-coordinate chart on the original parameter
space carries this mark quotient to the integral costalk of the good
complement. -/
def costalkCoefficient {O goodSet : Set P} (H : ResidualCoordinates F a O)
    (good : ∀ p∈H.chart.source,p∈goodSet ↔ (H.chart p).2≠0)
    (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ T.ker=c)
    (inv : Bijective (T.comp B₀)) (z : Basis (Fin (Module.finrank ℝ Z)) ℝ Z) :
    RelativeLattice (Fin (Module.finrank ℝ Z)) (Fin c) Z Y ≃+ costalk goodSet a c :=
  (determinant T B₀ inv z ((Module.finBasis ℝ T.ker).reindex (finCongr dim))).trans
    (orientationIso H goodSet good c pos dim).symm

#print axioms sum_bijective
#print axioms determinant_independent
#print axioms residual_on_quotient
#print axioms costalkCoefficient

end Graph
end CriticalEmbedding.Coefficients.ResidualMarkedSplitting
