import CriticalEmbedding.Coefficients.IntegralOrientationCover
import CriticalEmbedding.Coefficients.DiscriminantOrientationTransitions

/-!
# The primitive-generator cover of the original residual neighborhoods

The normal model can vary with the center. A chart reading first takes
the relative class to the true residual group, then evaluates at one
basis of that chart. The overlap homomorphism is locally constant by
the original-pair evaluation theorem. These charts construct the
double cover of the original integral costalks.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.ResidualOrientationCover

open Set Function Module
open FlagStarRows.ClosedIncidence NormalHomologyCostalk DiscriminantCostalkTransport
open IncidenceOrientation LocalRelativeHomology IntegralOrientationCover
open scoped Classical Topology

variable {P Q R : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

/-- The genuine residual equations in one parameter neighborhood. The
kernel on the right is allowed to be a different subspace at every
center. -/
structure Chart (Q R : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup R] [NormedSpace ℝ R] (G : Set P) (a : P) (c : ℕ) where
  read : Q →L[ℝ] R
  residual : P → read.ker
  neighborhood : Set P
  coordinates : ResidualCoordinates residual a neighborhood
  dim : Module.finrank ℝ read.ker=c
  good : ∀ v∈coordinates.chart.source,v∈G ↔ (coordinates.chart v).2≠0

namespace Chart

variable {G : Set P} {a a' : P} {c : ℕ} (H : Chart Q R G a c)

def basis : Basis (Fin c) ℝ H.read.ker :=
  (Module.finBasis ℝ H.read.ker).reindex (finCongr H.dim)

def numeric (pos : 0<c) : (integral c).obj (normalPair H.read.ker) ≃+ ℤ :=
  (NormalOrientationClass.positiveClassIso pos H.basis).trans
    (evaluate basisSign H.basis basisSign_self basisSign_comp)

def point (p : P) (inside : p∈H.coordinates.chart.source) (outside : p∉G) : Locus H.coordinates :=
  ⟨p,inside,not_ne_iff.mp (fun nonzero => outside ((H.good p inside).mpr nonzero))⟩

def reading (pos : 0<c) (p : P) (inside : p∈H.coordinates.chart.source) (outside : p∉G) :
    costalk G p c ≃+ ℤ :=
  (trivialization H.coordinates G H.good (H.point p inside outside) c).trans (H.numeric pos)

theorem constant_near (J : Chart Q R G a' c) (pos : 0<c) (p : P)
    (hi : p∈H.coordinates.chart.source) (hj : p∈J.coordinates.chart.source) (hp : p∉G) :
    ∃ U : Set P,IsOpen U ∧ p∈U ∧ ∀ q∈U,∀ (qi : q∈H.coordinates.chart.source)
      (qj : q∈J.coordinates.chart.source) (hq : q∉G),
      (H.reading pos q qi hq).symm.trans (J.reading pos q qj hq)=
        (H.reading pos p hi hp).symm.trans (J.reading pos p hj hp) := by
  let center : DiscriminantOrientationTransitions.Common H.coordinates J.coordinates :=
    ⟨p,(H.point p hi hp).property,(J.point p hj hp).property⟩
  obtain ⟨U,op,has,fixed⟩ := DiscriminantOrientationTransitions.in_patches
    H.coordinates J.coordinates G H.good J.good center c
  refine ⟨U,op,has,?_⟩
  intro q hU qi qj hq
  let v : DiscriminantOrientationTransitions.Common H.coordinates J.coordinates :=
    ⟨q,(H.point q qi hq).property,(J.point q qj hq).property⟩
  apply AddEquiv.ext
  intro z
  let k := (H.numeric pos).symm z
  exact congrArg (J.numeric pos) (congrArg
    (fun h : (integral c).obj (normalPair H.read.ker) ≃+ (integral c).obj (normalPair J.read.ker) => h k)
    (fixed v hU))

private theorem reading_transport (pos : 0<c) (x y : P)
    (hx : x∈H.coordinates.chart.source) (hy : y∈H.coordinates.chart.source)
    (outx : x∉G) (outy : y∉G) (v : costalk G x c) :
    H.reading pos y hy outy
      (DiscriminantCostalkTransport.transport H.coordinates G H.good
        (H.point x hx outx) (H.point y hy outy) c v) =
      H.reading pos x hx outx v :=
  congrArg (H.numeric pos) (trivialization_transports H.coordinates G H.good
    (H.point x hx outx) (H.point y hy outy) c v)

end Chart

variable {G : Set P} {c : ℕ} {B : Type*} [TopologicalSpace B]
  (parameter : B → P) (continuous_parameter : Continuous parameter)
  (bad : ∀ b,parameter b∉G) (pos : 0<c) (charts : ∀ b,Chart Q R G (parameter b) c)

def domain (i : B) : Set B := parameter ⁻¹' (charts i).coordinates.chart.source

def read (i b : B) : costalk G (parameter b) c ≃+ ℤ :=
  if inside : parameter b∈(charts i).coordinates.chart.source then
    (charts i).reading pos (parameter b) inside (bad b)
  else (charts b).reading pos (parameter b) (charts b).coordinates.center (bad b)

theorem read_on (i b : B) (hb : b∈domain parameter charts i) :
    read parameter bad pos charts i b=(charts i).reading pos (parameter b) hb (bad b) := by
  exact dif_pos hb

/-- The topology of the generator cover is constructed from open sets
in the original parameter space. -/
def atlas : Atlas (ι := B) (fun b => costalk G (parameter b) c) where
  domain := domain parameter charts
  opens i := (charts i).coordinates.chart.open_source.preimage continuous_parameter
  atPoint := id
  contains b := (charts b).coordinates.center
  read := read parameter bad pos charts
  overlap := by
    intro i j b hb
    obtain ⟨U,op,has,fixed⟩ := (charts i).constant_near (charts j) pos (parameter b) hb.1 hb.2 (bad b)
    refine ⟨parameter ⁻¹' U,op.preimage continuous_parameter,has,?_⟩
    intro q hq hnear
    rw [read_on parameter bad pos charts i q hnear.1,read_on parameter bad pos charts j q hnear.2,
      read_on parameter bad pos charts i b hb.1,read_on parameter bad pos charts j b hb.2]
    exact fixed (parameter q) hq hnear.1 hnear.2 (bad q)

theorem chart_generator (i : B)
    (x : (atlas parameter continuous_parameter bad pos charts).Total)
    (inside : x.proj∈domain parameter charts i) :
    ((atlas parameter continuous_parameter bad pos charts).core.localTriv i x).2.val=
      (charts i).reading pos (parameter x.proj) inside (bad x.proj)
        ((atlas parameter continuous_parameter bad pos charts).primitive x).val := by
  rw [← read_on parameter bad pos charts i x.proj inside]
  exact (atlas parameter continuous_parameter bad pos charts).chart_reads i x

private theorem read_on_apply (i b : B) (hb : b∈domain parameter charts i)
    (v : costalk G (parameter b) c) :
    read parameter bad pos charts i b v =
      (charts i).reading pos (parameter b) hb (bad b) v :=
  congrArg (fun e : costalk G (parameter b) c ≃+ ℤ => e v)
    (read_on parameter bad pos charts i b hb)

set_option maxHeartbeats 800000 in
/-- The coordinates also read the original transported class at every
nearby point. This specifies the sheet over the endpoint of a chart
translation without choosing an orientation. -/
theorem horizontal_reading (i b₁ b₂ : B) (h₁ : b₁∈domain parameter charts i) (h₂ : b₂∈domain parameter charts i)
    (v : costalk G (parameter b₁) c) :
    let H := charts i
    let p := H.point (parameter b₁) h₁ (bad b₁)
    let q := H.point (parameter b₂) h₂ (bad b₂)
    read parameter bad pos charts i b₂ (DiscriminantCostalkTransport.transport H.coordinates G H.good p q c v)=
      read parameter bad pos charts i b₁ v := by
  intro H p q
  let w : costalk G (parameter b₂) c :=
    DiscriminantCostalkTransport.transport H.coordinates G H.good p q c v
  exact (read_on_apply parameter bad pos charts i b₂ h₂ w).trans
    ((Chart.reading_transport H pos (parameter b₁) (parameter b₂) h₁ h₂ (bad b₁) (bad b₂) v).trans
      (read_on_apply parameter bad pos charts i b₁ h₁ v).symm)

#print axioms Chart.constant_near
#print axioms atlas
#print axioms chart_generator
#print axioms horizontal_reading

end CriticalEmbedding.Coefficients.ResidualOrientationCover
