import CriticalEmbedding.Feedback.PhysicalHistoryMean
import CriticalEmbedding.Feedback.DivideNormalChart

/-! # One angular family for both reference scales

The placement of the normal chart divides the reference map and its
slope together. The stress, normal rows, frame and metric stay fixed.
Thus every integral in the actual signed history uses its original
source, including the indicator family and its angular measure.
-/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»}
  (N : NormalMeanChart S k site.reference (site.chart i) site.σ)

def historyDividedChart : NormalMeanChart S k site.G (site.chart i) site.slope := by
  have ref : site.reference = (site.scale:ℝ) • site.G := by
    funext x
    exact (smul_inv_smul₀ site.scale.property.ne' (site.reference x)).symm
  exact divideNormalChart N (site.scale:ℝ) site.scale.property.ne' ref rfl

local notation "N₀" => historyDividedChart (site:=site) (i:=i) N

def historyDividedMenu {z : X} (hz : z ∈ N.domain) (R : PhysicalMeanMenu N z hz Kθ) :
    PhysicalMeanMenu N₀ z hz Kθ where
  count := R.count
  count_pos := R.count_pos
  dim := R.dim
  coordinates := R.coordinates
  law := R.law
  mark := R.mark
  integrable := R.integrable

variable (A : (z : N.domain) → PhysicalMeanCover N z.1 z.2 Kθ)

def historyDividedCover (z : (N₀).domain) : PhysicalMeanCover N₀ z.1 z.2 Kθ where
  count := (A z).count
  menu j := historyDividedMenu N z.2 ((A z).menu j)
  signed := (A z).signed
  mask := (A z).mask
  guard := (A z).guard
  partition := (A z).partition

local notation "A₀" => historyDividedCover N A

theorem history_divided_selection (z : N.domain) (q : ℕ) (C : ℝ) (H : StrongDual ℝ S) :
    (A₀ z).selected q C H = (A z).selected q C H := rfl

#print axioms historyDividedChart
#print axioms historyDividedMenu
#print axioms historyDividedCover
#print axioms history_divided_selection

/-- Read the very same labels and measures on the divided chart.
Only the proof of the geometric scale has changed. -/
def historyDividedSource (L : MaterialPrimarySource A) : MaterialPrimarySource A₀ where
  center := L.center
  site := L.site
  centerJacobian := L.centerJacobian
  nativeMeasure := L.nativeMeasure
  observation := L.observation
  scalar := L.scalar
  realPosition := L.realPosition
  imagPosition := L.imagPosition
  realSmooth := L.realSmooth
  imagSmooth := L.imagSmooth
  order := L.order
  resolved := L.resolved
  regular := L.regular
  transport := L.transport
  physical := L.physical
  profile := L.profile
  leading := L.leading
  profileMass := L.profileMass
  productIntegrable := L.productIntegrable
  sigmaNative := L.sigmaNative
  sigmaAngular := L.sigmaAngular

theorem history_divided_law (L : MaterialPrimarySource A) :
    (historyDividedSource N A L).siteLaw = L.siteLaw ∧
    (historyDividedSource N A L).siteIntensity = L.siteIntensity := by
  constructor
  · funext x
    rcases hx : L.site x with _|⟨z,i,j⟩ <;>
      simp only [MaterialPrimarySource.siteLaw,historyDividedSource,hx] <;> rfl
  · funext t x
    rcases hx : L.site x with _|⟨z,i,j⟩ <;>
      simp only [MaterialPrimarySource.siteIntensity,historyDividedSource,hx] <;> rfl

theorem history_divided_taylor (L : MaterialPrimarySource A) :
    (historyDividedSource N A L).toTaylor = L.toTaylor := by
  have laws := history_divided_law N A L
  unfold MaterialPrimarySource.toTaylor
  rw [laws.1,laws.2] <;> rfl

#print axioms historyDividedSource
#print axioms history_divided_law
#print axioms history_divided_taylor

/-- Compare the readouts before applying the recursion. The integral
operator is never reduced through a measure or a derivative. -/
theorem history_divided_operator (T₀ : MaterialPrimaryTable A₀) (T : MaterialPrimaryTable A)
    (same : ∀ z b j, T₀.source z b j = historyDividedSource N A (T.source z b j)) :
    T₀.operator = T.operator := by
  funext a t z
  unfold MaterialPrimaryTable.operator
  refine Finset.sum_congr rfl ?_
  intro b _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [same,history_divided_taylor]

#print axioms history_divided_operator

theorem history_divided_series (target : N.domain → StrongDual ℝ S) (C : ℝ)
    (op : ℕ → MeanIntensityField A → N.domain → StrongDual ℝ S) (p : ℕ) :
    constructedMeanGrade A₀ target C op p = constructedMeanGrade A target C op p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have first : (constructedMeanGrade A₀ target C op p).1 =
        (constructedMeanGrade A target C op p).1 := by
      cases p with
      | zero =>
        exact (constructedMeanGrade_initial A₀ target C op).1.trans
          (constructedMeanGrade_initial A target C op).1.symm
      | succ p =>
        funext z
        rw [constructedMeanGrade_higher A₀,constructedMeanGrade_higher A]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [ih (p+1-(j.val+1)) (by omega)]
    refine Prod.ext first ?_
    rw [constructedMeanGrade_intensity A₀,constructedMeanGrade_intensity A,first] <;> rfl

#print axioms history_divided_series

variable (G : SpatialGaussianFamily A I)
  (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

def historyDividedFamily : SpatialGaussianFamily A₀ I where
  labels := G.labels
  haar := G.haar
  additiveHaar := G.additiveHaar
  compactAngle := G.compactAngle
  weights := G.weights
  weightsContinuous := G.weightsContinuous
  law := G.law
  jacobian := G.jacobian
  nonzeroJacobian := G.nonzeroJacobian
  transport := G.transport
  menu := G.menu
  measurableDamping := G.measurableDamping
  positiveDamping := G.positiveDamping
  centers := G.centers
  offsets := G.offsets
  radius := G.radius
  plan := G.plan
  shrink := G.shrink
  order := G.order

local notation "G₀" => historyDividedFamily N A G

include pol in
theorem history_divided_energy (a : I) :
    GaussianSourcePlan.EnergyAgreement ((G₀).plan a) ((G₀).measureData a) :=
  ⟨(pol a).active,(pol a).leading⟩

local notation "pol₀" => history_divided_energy N A G pol

private theorem history_divided_mother (a : I) :
    (G₀).mother pol₀ a = historyDividedSource N A (G.mother pol a) := rfl

theorem history_divided_source (a : I) (x : X) :
    ((G₀).mother pol₀ a).siteLaw x = (G.mother pol a).siteLaw x ∧
    ((G₀).mother pol₀ a).centerJacobian x = (G.mother pol a).centerJacobian x ∧
    ((G₀).mother pol₀ a).realPosition = (G.mother pol a).realPosition ∧
    ((G₀).mother pol₀ a).imagPosition = (G.mother pol a).imagPosition := by
  rw [history_divided_mother]
  exact ⟨congrFun (history_divided_law N A (G.mother pol a)).1 x,rfl,rfl,rfl⟩

theorem history_divided_table : ((G₀).table pol₀).operator = (G.table pol).operator := by
  apply history_divided_operator N A
  intro z b j
  change ((G₀).mother pol₀ ((G.labels z).symm ⟨b,j⟩)).atNativeCenter z.val = _
  rw [history_divided_mother] <;> rfl

#print axioms historyDividedFamily
#print axioms history_divided_energy
#print axioms history_divided_source
#print axioms history_divided_table

variable (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M))
  (C : ℝ) (degree : ℕ)

theorem history_divided_grade :
    constructedMeanGrade A₀ (fun z => (N₀).readGlobalMeanTensor T z.1) C
      ((G₀).table pol₀).operator degree =
    constructedMeanGrade A (fun z => N.readGlobalMeanTensor T z.1) C
      (G.table pol).operator degree := by
  rw [history_divided_table]
  exact history_divided_series N A _ C (G.table pol).operator degree

theorem history_divided_difference :
    (N₀).materialMeanDifference A₀ ((G₀).table pol₀) T C degree =
    N.materialMeanDifference A (G.table pol) T C degree := by
  funext x
  by_cases hx : x ∈ N.domain
  · have live : x ∈ (N₀).domain := hx
    simp only [NormalMeanChart.materialMeanDifference,dif_pos live,dif_pos hx]
    rw [history_divided_grade,history_divided_table] <;> rfl
  · have off : x ∉ (N₀).domain := hx
    simp only [NormalMeanChart.materialMeanDifference,dif_neg off,dif_neg hx]

theorem history_divided_weight (d : Pos) :
    (G₀).historyIntensity pol₀ T C degree d = G.historyIntensity pol T C degree d ∧
    ∀ a, (G₀).historyWeight pol₀ T C degree a d = G.historyWeight pol T C degree a d := by
  have intensity : (G₀).historyIntensity pol₀ T C degree d = G.historyIntensity pol T C degree d := by
    funext z b l
    unfold SpatialGaussianFamily.historyIntensity
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [history_divided_grade]
  refine ⟨intensity,?_⟩
  intro a
  funext x θ
  simp only [SpatialGaussianFamily.historyWeight,history_divided_mother,intensity,
    (history_divided_law N A (G.mother pol a)).2] <;> rfl

theorem history_divided_mean (d : Pos) :
    (G₀).historyMean pol₀ T C degree d = G.historyMean pol T C degree d := by
  funext z
  unfold SpatialGaussianFamily.historyMean
  refine Finset.sum_congr rfl ?_
  intro a _
  have law := (history_divided_law N A (G.mother pol a)).1
  have weight := (history_divided_weight N A G pol T C degree d).2 a
  simp only [weight,history_divided_mother,law] <;> rfl

#print axioms history_divided_grade
#print axioms history_divided_difference
#print axioms history_divided_weight
#print axioms history_divided_mean

end CriticalEmbedding.Endpoint
