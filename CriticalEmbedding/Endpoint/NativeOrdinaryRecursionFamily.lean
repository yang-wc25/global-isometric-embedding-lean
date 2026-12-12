import CriticalEmbedding.Endpoint.NativeRecursionJetBudget
import CriticalEmbedding.Endpoint.NativeAngularGround

/-!
# The ordinary recursion on the original angular source

The graph argument keeps the elected angular cell, its two right covectors,
left stresses, Hessian and its continued section point. The section of
the ordinary image is fixed first. Finite transport orders require a
common angular thickness along a compact part of the physical section.
-/

noncomputable section
open Set Metric Filter Matrix MvPolynomial MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical Matrix Matrix.Norms.Elementwise ComplexOrder MatrixOrder ComplexConjugate NNReal ENNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 CriticalEmbedding.Correction.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P04 Convergence Convergence.Smoothing CriticalEmbedding.Installation
open PrimaryGaussianTransport PhysicalSiteSampling
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

private theorem ordinary_irrational_sample {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (A : Set Z) (positive : μ A ≠ 0) (g : Z → ℝ) (C : ℝ≥0∞)
    (reg : AEMeasurable g ((μ.restrict A).withDensity (fun _ => (1 : ℝ≥0∞))))
    (dom : ((μ.restrict A).withDensity (fun _ => (1 : ℝ≥0∞))).map g ≤ C • volume) :
    ∃ t ∈ A, Irrational (g t) := by
  have avoid : ∀ᵐ x ∂(volume : Measure ℝ), Irrational x :=
    (Set.countable_range ((↑) : ℚ → ℝ)).ae_notMem volume
  have good : ∀ᵐ t ∂(μ.restrict A).withDensity (fun _ => (1 : ℝ≥0∞)), Irrational (g t) :=
    ae_of_ae_map reg ((Measure.absolutelyContinuous_of_le_smul dom).ae_le avoid)
  apply Measure.exists_mem_of_measure_ne_zero_of_ae positive
  simpa only [withDensity_const,one_smul] using good

variable {n k : ℕ} {S M : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "I₀" => Fin n
local notation "std" => (EuclideanSpace.basisFun I₀ ℝ).toBasis
local notation "Pos" => {t : ℝ // 0<t}
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ} {«D» : NormalMeanChart S k F e σ}

section AngularGround

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
variable {ξ : E n × Z → StrongDual ℝ (E n)} {o : E n × Z}

/-- The actual physical frequency ratio of the angular field. -/
def NativeAngularField.ordinaryRate (G : NativeAngularField «D» std (fderiv ℝ «D».row) ξ o) (p : X × Z) : ℝ :=
  nativePhysicalRatio «D».stress («D».metric p.1) std («D».row p.1) (fderiv ℝ «D».row p.1)
    (ξ p) (G.right p) (G.left p) (G.hessian p)

/-- Turn the original field into an ordinary material family on the
chosen kernel chart without extending or selecting any of its marks. -/
def NativeAngularField.ordinaryMaterial (G : NativeAngularField «D» std (fderiv ℝ «D».row) ξ o)
    {x₀ : E n} (c : KernelAtlasChart «D».row («D».row x₀).ker x₀)
    (ord : ∀ p∈G.guard,Module.finrank ℝ (mixedStressPencil «D».stress («D».row p.1) (ξ p)).ker=2) :
    OrdinaryRecursionMaterial «D» c (X × Z) where
  domain := G.guard ∩ Prod.fst ⁻¹' c.domain
  opened := G.isOpen_guard.inter (c.isOpen_domain.preimage continuous_fst)
  center := Prod.fst
  frequency := ξ
  rightMark := G.right
  leftMark := G.left
  hessian := G.hessian
  center_inside := fun _ h => h.2
  center_smooth := contDiffOn_fst
  frequency_smooth := G.face.mono inter_subset_left
  right_smooth := fun i => (G.smoothRight i).mono inter_subset_left
  left_smooth := fun i => (G.smoothLeft i).mono inter_subset_left
  hessian_smooth := fun i j => (contDiffOn_pi.mp (contDiffOn_pi.mp G.smoothHessian i) j).mono inter_subset_left
  sample := fun p h => G.physical p h.1
  ordinary := fun p h => ord p h.1

/-- Even when an angular ground was produced by the submersion
construction before fixing a specific surd, every original neighborhood
contains an irrational physical mark on its central spatial fiber. -/
theorem NativeAngularGround.exists_irrational_near {μ : Measure Z} [μ.IsAddHaarMeasure]
    (G : NativeAngularGround «D» std (fderiv ℝ «D».row) ξ μ o) (U : Set (X × Z)) («near» : U∈𝓝 o) :
    ∃ z : Z,(o.1,z)∈G.guard ∩ U ∧ Irrational (G.toNativeAngularField.ordinaryRate (o.1,z)) := by
  obtain ⟨r,hr,ru⟩ := Metric.mem_nhds_iff.mp «near»
  let B := closedBall (0:Z) 1
  let A := ball (0:Z) 1
  have hB : IsCompact B := isCompact_closedBall _ _
  obtain ⟨Op,V,cap,C,N,_,ox,_,oz,positive,hC,buy⟩ :=
    nativeHaarSampling_inner (o := o) hB r hr (G.purchase B hB)
  let a := cap
  let g := fun t : Z => G.toNativeAngularField.ordinaryRate (o.1,o.2+a • t)
  obtain ⟨maps,raw⟩ := buy o.1 ox o.2 oz a positive le_rfl
  have law := raw A isOpen_ball.measurableSet ball_subset_closedBall (fun _ => (1:ℝ≥0∞)) (1:ℝ≥0)
    (ae_of_all _ fun _ => by simp)
  obtain ⟨t,ht,irr⟩ := ordinary_irrational_sample μ A (measure_ball_pos μ (0:Z) zero_lt_one).ne'
    g ((1:ℝ≥0∞) * ENNReal.ofReal (C/a)) law.1 law.2.1
  exact ⟨o.2+a • t,⟨(maps (ball_subset_closedBall ht)).1,ru (maps (ball_subset_closedBall ht)).2⟩,irr⟩

end AngularGround

namespace PrimaryGaussianTransport.OrdinaryRecursionMaterial
section Spectrum

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x₀ : E n}
variable {c : KernelAtlasChart «D».row («D».row x₀).ker x₀} (T : OrdinaryRecursionMaterial «D» c P)
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (basis : Module.Basis κ ℝ («D».row x₀).ker)

def originalRate (p : P) :=
  nativePhysicalRatio «D».stress («D».metric (T.center p)) std («D».row (T.center p)) (fderiv ℝ «D».row (T.center p))
    (T.frequency p) (T.rightMark p) (T.leftMark p) (T.hessian p)

def branchPlus (p : P) := spectralPlus (gramCross (T.projected basis p)) (gramDet (T.projected basis p))
def branchMinus (p : P) := spectralMinus (gramCross (T.projected basis p)) (gramDet (T.projected basis p))

theorem originalRate_eq (sub : c.domain⊆«D».domain) (p : P) (hp : p∈T.domain) :
    T.originalRate p=T.branchPlus basis p/|T.branchMinus basis p| := by
  have h := nativeGraph_projected_pair «D» c basis sub _ (T.center_inside hp) _ _ _ _ (T.sample p hp)
  unfold originalRate nativePhysicalRatio branchPlus branchMinus spectralRatio
  rw [←h.2.2.1,←h.2.2.2] <;> rfl

theorem ordinary_branches (sub : c.domain⊆«D».domain) :
    ContDiffOn ℝ ∞ (T.branchPlus basis) T.domain ∧ ContDiffOn ℝ ∞ (T.branchMinus basis) T.domain ∧
      ∀ p∈T.domain,T.branchMinus basis p<0 := by
  have reg (i a) : ContDiffOn ℝ ∞ (fun p => T.projected basis p i a) T.domain :=
    nativeProjectedColumn_smoothOn T.domain «D».domain T.hessian T.center
      (fun p => (T.arrays basis p).direction) (T.left basis) (fun p => nativeRightColumn (T.rightMark p))
      T.hessian_smooth T.center_smooth (fun p hp => sub (T.center_inside hp))
      (fun p hp => (T.sample p hp).2.2.1) (fun p hp => (T.sample p hp).2.2.2.2.1)
      (fun l a i => nativeGraphSymbol_joint «D» c basis T.domain T.center (fun _ =>
        InnerProductSpace.toDual ℝ X ((EuclideanSpace.basisFun I₀ ℝ) l)) T.center_smooth
        T.center_inside contDiffOn_const a i)
      (fun a i => Complex.ofRealCLM.contDiff.comp_contDiffOn
        (nativeGraphLeft_smooth «D» c basis T.domain T.leftMark T.left_smooth a i))
      (nativeRightColumn_smoothOn T.domain T.rightMark T.right_smooth) i a
  have pos (p : P) (hp : p∈T.domain) : (twoColumnGram (T.projected basis p)).PosDef :=
    (nativeGraph_projected_pair «D» c basis sub _ (T.center_inside hp) _ _ _ _ (T.sample p hp)).2.1
  have smooth := physical_branches_smooth (U := T.projected basis) reg pos
  exact ⟨smooth.1,smooth.2,fun p hp => spectralMinus_neg (gramDet_pos_of_posDef _ (pos p hp))⟩

/-- For an arbitrary irrational mark the two signed branches already
exclude every shifted denominator at that point. -/
theorem divisors_of_irrational (sub : c.domain⊆«D».domain) (p : P) (hp : p∈T.domain)
    (irr : Irrational (T.originalRate p)) (s : ℕ) : T.Divisors basis s p := by
  intro i hi j hj
  have pos : (twoColumnGram (T.projected basis p)).PosDef :=
    (nativeGraph_projected_pair «D» c basis sub _ (T.center_inside hp) _ _ _ _ (T.sample p hp)).2.1
  rw [T.originalRate_eq basis sub p hp] at irr
  exact native_shifted_poles_nonzero (T.projected basis p) pos irr i j

/-- The arithmetic constant is common to the whole compact graph with
the same quadratic target. A positive angular thickness and a branch
floor are chosen separately for each finite degree. -/
theorem exists_surd_tubes (sub : c.domain⊆«D».domain) (K : Set P) (ck : IsCompact K)
    (ki : K⊆T.domain) (q : ℚ) (ratio : ∀ p∈K,T.originalRate p=quadraticSurd q) :
    ∃ fee > (0:ℝ),
      (∀ p∈K,∀ i j : ℕ,fee/((i:ℝ)+1)^2≤
        |((i:ℝ)+1)*T.branchPlus basis p+((j:ℝ)+1)*T.branchMinus basis p|) ∧
      ∀ s : ℕ,∃ δ > (0:ℝ),∃ floor > (0:ℝ),∀ p∈cthickening δ K,
        (∀ i≤3*s+n,∀ j≤3*s+n,floor<
          |((i:ℝ)+1)*T.branchPlus basis p+((j:ℝ)+1)*T.branchMinus basis p|) ∧ T.Divisors basis s p := by
  have spec := T.ordinary_branches basis sub
  have neg p (hp : p∈K) := spec.2.2 p (ki hp)
  have lo : ∃ t > (0:ℝ),∀ p∈K,t≤|T.branchMinus basis p| := by
    by_cases ne : K.Nonempty
    · obtain ⟨p,hp,minimal⟩ := ck.exists_isMinOn ne (spec.2.1.continuousOn.abs.mono ki)
      exact ⟨_,abs_pos.mpr (neg p hp).ne, isMinOn_iff.mp minimal⟩
    · exact ⟨1,zero_lt_one,fun p hp => False.elim (ne ⟨p,hp⟩)⟩
  obtain ⟨t,ht,lower⟩ := lo
  obtain ⟨η,hη,_,pay⟩ := exists_uniform_quadratic_shifted_floor (T.branchPlus basis) (T.branchMinus basis) q
    ht neg lower (fun p hp => (ratio p hp).symm.trans (T.originalRate_eq basis sub p (ki hp)))
  have price (p : P) (hp : p∈K) (i j : ℕ) := (pay p hp i j).1
  refine ⟨t*η,mul_pos ht hη,price,?_⟩
  intro s
  obtain ⟨δ,floor,hd,hf,bound⟩ := compact_shifted_divisor_patch K ck (T.branchPlus basis) (T.branchMinus basis)
    (fun p hp => spec.1.continuousOn.continuousAt (T.opened.mem_nhds (ki hp)))
    (fun p hp => spec.2.1.continuousOn.continuousAt (T.opened.mem_nhds (ki hp)))
    (t*η) (mul_pos ht hη) price (3*s+n)
  refine ⟨δ,hd,floor,hf,?_⟩
  intro p hp
  refine ⟨bound p hp,?_⟩
  intro i hi j hj
  exact abs_pos.mp (hf.trans (bound p hp i hi j hj))

end Spectrum
end PrimaryGaussianTransport.OrdinaryRecursionMaterial

section ElectedSection

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
variable {x₀ : E n} {c : KernelAtlasChart «D».row («D».row x₀).ker x₀}

/-- An actual continued angular section. The source retains its
purchased positive-width sampling law, including its cutoff and scale.
The ratio assertion concerns only the center of each affine fiber. -/
structure OrdinaryAngularSection (T : OrdinaryRecursionMaterial «D» c (X × Z))
    (μ : Measure Z) (support : Set Z) where
  point : X → Z
  target : ℚ
  scale : ℝ
  constant : ℝ
  cutoff : ℕ
  scale_pos : 0<scale
  constant_pos : 0<constant
  center : ∀ p,T.center p=p.1
  purchased : ∀ᶠ x in 𝓝 x₀,ContinuousAt point x ∧ (x,point x)∈T.domain ∧
    T.originalRate (x,point x)=quadraticSurd target ∧
    NativeFiberSampling μ T.originalRate x (point x) T.domain support scale constant cutoff

/-- Transfer an already purchased true fiber to a material chart. The
source law and the rate agree on all of the original compact support
at every scale admitted by the purchase. -/
theorem nativeFiberSampling_pull {A B : Type*} (m : Measure Z) (f : A × Z → ℝ)
    (g : B × Z → ℝ) (p : A) (q : B) (z : Z) (U : Set (A × Z)) (V : Set (B × Z))
    (support : Set Z) (scale C : ℝ) (N : ℕ)
    (fee : NativeFiberSampling m f p z U support scale C N)
    (transfer : ∀ t : Z,(p,t)∈U → (q,t)∈V ∧ f (p,t)=g (q,t)) :
    NativeFiberSampling m g q z V support scale C N := by
  intro a ha hsmall
  obtain ⟨maps,read⟩ := fee a ha hsmall
  refine ⟨fun θ hθ => (transfer _ (maps hθ)).1,?_⟩
  intro L measurable inside w K bound
  let law := (m.restrict L).withDensity w
  let r := fun θ : Z => f (p,z+a • θ)
  let s := fun θ : Z => g (q,z+a • θ)
  have sites : ∀ᵐ θ ∂law,θ∈L := (withDensity_absolutelyContinuous (m.restrict L) w).ae_le (ae_restrict_mem measurable)
  have eq : r=ᵐ[law] s := sites.mono (fun θ hθ => (transfer _ (maps (inside hθ))).2)
  obtain ⟨reg,dom,bad⟩ := read L measurable inside w K bound
  refine ⟨reg.congr eq,(Measure.map_congr eq) ▸ dom,?_⟩
  intro ε hε hmax
  have bands : {θ | ∃ j : ℕ,0<j ∧ ∃ a : ℤ,|(j:ℝ)*r θ-(a:ℝ)|<ε/(j:ℝ)^2} =ᵐ[law]
      {θ | ∃ j : ℕ,0<j ∧ ∃ a : ℤ,|(j:ℝ)*s θ-(a:ℝ)|<ε/(j:ℝ)^2} :=
    eq.mono (fun θ h => by simp only [mem_setOf_eq,h])
  exact (measure_congr bands) ▸ bad ε hε hmax

end ElectedSection

section ActualCell

variable {r : ℕ} {P K κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]
variable («D») {x₀ : E n} (hx₀ : x₀∈«D».domain) (c : KernelAtlasChart «D».row («D».row x₀).ker x₀)
variable (s : NativeCubicCenter r «D».stress («D».metric x₀) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis («D».row x₀) (fderiv ℝ «D».row x₀) P K κ)
variable (A : NativeMarkedCell r (E n) P (E n) S (E k) (Fin n))
local notation "Zₐ" => NativeMarkSource r A.d
variable (op : IsOpen A.guard) (sm : A.smoothOnGuard) {μ : Measure (NativeMarkSource r A.d)} {support : Set (NativeMarkSource r A.d)}
variable (atBase : A.works «D».stress («D».metric x₀) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis s μ support («D».nativeChartJet x₀))

/-- The ordinary corank at every marked angle follows by applying the
native inverse-chart characterization at the angle it actually produced. -/
theorem originalCell_ordinary (p : X × Zₐ)
    (hp : p∈(markedCellAngularField «D» std x₀ hx₀ s A op sm atBase).guard) :
    Module.finrank ℝ (mixedStressPencil «D».stress («D».row p.1) (s.chart (1,A.angle («D».nativeCellPoint A p)))).ker=2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,full,_⟩ := atBase
  have key := full («D».nativeCellPoint A p) hp.2
  exact ((key.2.2 _ key.1).mpr rfl).1

/-- The ordinary material descriptor is the one selected marked cell.
All its data are definitional readings of the native chart and physical
jet, including away from the distinguished surd point. -/
def originalCellRecursionMaterial : OrdinaryRecursionMaterial «D» c (X × Zₐ) :=
  (markedCellAngularField «D» std x₀ hx₀ s A op sm atBase).ordinaryMaterial c
    (originalCell_ordinary «D» hx₀ s A op sm atBase)

/-- Pull back the true moving surd section and its Haar-law estimate
along x ↦ (x,D.row x,D(D.row) x). The physical metric may vary in x.
Its effects on these null-column shape readings cancel by the exact
metric-independence identity. -/
def originalCellAngularSection (scale_pos : 0<A.scale) (cost_pos : 0<A.constant)
    («near» : ∀ᶠ x in 𝓝 x₀,A.works «D».stress («D».metric x₀) std s μ support («D».nativeChartJet x)) :
    OrdinaryAngularSection (originalCellRecursionMaterial «D» hx₀ c s A op sm atBase) μ support := by
  let T := originalCellRecursionMaterial «D» hx₀ c s A op sm atBase
  let z := fun x => A.sectionPoint («D».nativeChartJet x)
  let raw := fun p : (X × ((S →L[ℝ] E k) × (X →L[ℝ] S →L[ℝ] E k))) × Zₐ =>
    nativePhysicalRatio «D».stress («D».metric x₀) std p.1.2.1 p.1.2.2
    (s.chart (1,A.angle p)) (A.right p) (A.left p) (A.hessian p)
  refine ⟨z,A.surd,A.scale,A.constant,A.cutoff,scale_pos,cost_pos,fun _ => rfl,?_⟩
  filter_upwards [«near»,«D».openDomain.mem_nhds hx₀,c.isOpen_domain.mem_nhds c.center_mem] with x paid xd xc
  obtain ⟨anchor,cont,_,_,_,_,rate,_,_,_,_,sample,_,push⟩ := paid
  have cert (θ : Zₐ) (h : («D».nativeChartJet x,θ)∈A.guard) :
      (x,θ)∈T.domain ∧ raw («D».nativeChartJet x,θ)=T.originalRate (x,θ) := by
    let p := («D».nativeChartJet x,θ)
    have null := (sample p h).1.1
    refine ⟨⟨⟨xd,h⟩,xc⟩,?_⟩
    exact native_ground_ratio_metric «D».stress («D».row x) («D».onto x xd) («D».metric x₀) («D».metric x)
      («D».positive x₀ hx₀) («D».positive x xd) std (fderiv ℝ «D».row x) _ _ _ null _
  have center := cert (z x) anchor
  refine ⟨cont.continuousAt.comp («D».nativeChartJet_smooth.contDiffAt («D».openDomain.mem_nhds xd)).continuousAt,
    center.1,center.2.symm.trans rate,?_⟩
  exact nativeFiberSampling_pull μ raw T.originalRate («D».nativeChartJet x) x (z x) A.guard T.domain
    support A.scale A.constant A.cutoff push cert

/-- The actual phase construction elects the marked cell, a positive
spectral window and a genuine surd section of the original measure. -/
theorem exists_originalCell_recursion_section (hr : 4≤r)
    (balance : Module.finrank ℝ S=Module.finrank ℝ (E k)+Module.finrank ℝ X)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X (TangentSpace 𝓘(ℝ,X) : M → Type _))
    (base : X → M) (regular : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ base)
    (law : ∀ d,Measure (NativeMarkSource r d)) (haar : ∀ d,(law d).IsAddHaarMeasure)
    (body : ∀ d,Set (NativeMarkSource r d)) (comp : ∀ d,IsCompact (body d)) :
    ∃ (A : NativeMarkedCell r X P X S (E k) I₀) (op : IsOpen A.guard) (sm : A.smoothOnGuard)
      (hit : A.works «D».stress («D».metric x₀) std s (law A.d) (body A.d) («D».nativeChartJet x₀)),
      let T := originalCellRecursionMaterial «D» hx₀ c s A op sm hit
      ∃ data : OrdinaryAngularSection T (law A.d) (body A.d),
        data.point=(fun x => A.sectionPoint («D».nativeChartJet x)) ∧ data.target=A.surd ∧
        data.scale=A.scale ∧ data.constant=A.constant ∧ data.cutoff=A.cutoff := by
  obtain ⟨cell,sc,cc,opened,smooth,δ,hδ,tube⟩ := exists_smooth_native_marked_cell hr «D».stress
    («D».metric x₀) («D».positive x₀ hx₀) std balance («D».row x₀) (fderiv ℝ «D».row x₀) s g x₀ base regular
    law haar body comp
  have hit := tube («D».nativeChartJet x₀) (mem_ball_self hδ)
  have «near» := («D».nativeChartJet_smooth.contDiffAt («D».openDomain.mem_nhds hx₀)).continuousAt.eventually
    (ball_mem_nhds («D».nativeChartJet x₀) hδ)
  have works := «near».mono (fun x hx => tube («D».nativeChartJet x) hx)
  exact ⟨cell,opened,smooth,hit,originalCellAngularSection «D» hx₀ c s cell opened smooth hit sc cc works,
    rfl,rfl,rfl,rfl,rfl⟩

end ActualCell

section OriginalLaw

variable {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The measure here is the elected compact restriction of the native
Haar law with its original angular density. Only the cubature rule uses
the independently normalized probability. -/
def originalFiberSampling (μ : Measure Z) [μ.IsAddHaarMeasure] (K : Set Z) (ck : IsCompact K)
    (sites : Finset (I₀ → ℤ)) (count : ℕ) (weight : ↥sites → K → ℝ≥0) (cw : ∀ i,Continuous (weight i))
    (moments : ↥sites → K → V)
    (rules : ∀ i,PositiveMomentRule (samplingProbability ((compactMaterialHaar K μ).withDensity
      (fun θ => (weight i θ:ℝ≥0∞)))) (moments i) count) :
    PhysicalSiteSampling K V sites count := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp ck
  letI : IsFiniteMeasure (compactMaterialHaar K μ) := (compactMaterialHaar_spec K μ ck).1
  exact ⟨fun i => (compactMaterialHaar K μ).withDensity (fun θ => (weight i θ:ℝ≥0∞)),
    fun i => compactMaterialHaar_weight_finite _ _ (cw i),moments,rules⟩

/-- One angular scale works for the entire original compact support
and for every spatial point of the compact moving-center graph. -/
theorem exists_affine_section_tube (A : Set X) (B : Set Z) (ck : IsCompact B)
    (point : X → Z) (δ : ℝ) (hd : 0<δ) :
    ∃ a₀ > (0:ℝ),∀ x∈A,∀ a∈Icc (0:ℝ) a₀,∀ θ∈B,
      (x,point x+a • θ)∈cthickening δ ((fun u => (u,point u)) '' A) := by
  obtain ⟨m,bound⟩ := ck.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  let M := |m|+1
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨δ/M,div_pos hd hM,?_⟩
  intro x hx a ha θ hθ
  refine mem_cthickening_of_dist_le (x,point x+a • θ) (x,point x) δ
    ((fun u => (u,point u)) '' A) ⟨x,hx,rfl⟩ ?_
  have normθ : ‖θ‖≤M := by
    have h := bound θ hθ
    change ‖θ‖≤m at h
    dsimp [M]
    linarith [le_abs_self m]
  have price := (le_div_iff₀ hM).mp ha.2
  have distEq : _root_.dist (point x+a • θ) (point x)=‖a • θ‖ := by
    rw [dist_eq_norm,show point x+a • θ-point x=a • θ by abel]
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,distEq,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1]
  exact (mul_le_mul_of_nonneg_left normθ ha.1).trans price

variable {x₀ : E n} {c : KernelAtlasChart «D».row («D».row x₀).ker x₀}
variable {T : OrdinaryRecursionMaterial «D» c (E n × Z)} {μ : Measure Z} [μ.IsAddHaarMeasure] {support : Set Z}
variable (family : OrdinaryAngularSection T μ support)
variable {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
variable (basis : Module.Basis κ ℝ («D».row x₀).ker) (probe : Matrix τ κ ℂ) (cols : Matrix (Fin n) τ ℂ)

/-- The output evaluated on the original angular fiber at every lattice
site. The histories, points, source weights and carrier fields in this
statement are computed from the same data as its metric variation. -/
def OrdinaryAngularSection.LatticeMetric (ck : IsCompact support) (χ : X → ℝ)
    (s J L : ℕ) (ε rad a₀ price : ℝ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Prop :=
  let G := F ∘ (e.symm : X → M)
  let str := fun _ : X => ContinuousLinearMap.id ℝ (E k)
  ∀ a∈Ioc (0:ℝ) a₀,∀ (r d v b : Pos),(r:ℝ)≤d → (d:ℝ)≤b → (b:ℝ)≤1 → (v:ℝ)≤(d:ℝ)^2 →
  ∀ sites : Finset (I₀ → ℤ),(∀ i∈sites,physicalLatticeSite (r:ℝ) i∈closedBall x₀ ε) →
  ∀ (count : ℕ) (weight : ↥sites → support → ℝ≥0) (cw : ∀ i,Continuous (weight i))
    (moments : ↥sites → support → V) (rules : ∀ i,PositiveMomentRule
      (samplingProbability ((compactMaterialHaar support μ).withDensity (fun θ => (weight i θ:ℝ≥0∞))))
      (moments i) count),
  let R := originalFiberSampling μ support ck sites count weight cw moments rules
  let z := fun l : Slot sites count => PhysicalSiteSampling.center r l.1
  let p := fun l : Slot sites count => (z l,family.point (z l)+a • ((R.rule l.1).node l.2).val)
  ∃ member : ∀ l,p l∈T.domain,∀ (θ : X → ℝ) (t : X → ℝ≥0) (cap : ℝ),0≤cap →
    (∀ i,R.centerPrice r θ t i≤cap) → ∀ x∈closedBall x₀ ε,∀ ρ∈Icc (0:ℝ) 1,
    ∀ im : Bool,∀ u w : X,
    let q := fun l => physicalCutChannel χ (T.hessian (p l)) (T.sample _ (member l)).2.2.1
      (T.sample _ (member l)).2.2.2.2.1 (T.frequency (p l)) (z l) d ρ
      (T.history basis probe cols s (p l) (member l)) im
    let field := R.field r d θ t (fun i j => q (i,j))
    ForcingJet J v (ball x₀ rad) {x}
      (primaryMetricVariation G (reconstructedPosition «D».stress σ G field «D».frame str) u w)
      (cap*Real.sqrt count*price*‖«D».stress.symm (symmetricSquareProduct X u w)‖*
        ((d:ℝ)^3*(((d:ℝ)/(b:ℝ))^s+ρ^(L+1)))*((d:ℝ)/(r:ℝ))^((n:ℝ)/2))

/-- The image section and the spatial ball are fixed before any
transport or derivative order. The late angular thickness is common
over this whole ball and over the entire original support. -/
theorem OrdinaryAngularSection.exists_affine_lattice (ck : IsCompact support)
    (sub : c.domain⊆«D».domain) (balance : Module.finrank ℝ S=Module.finrank ℝ (E k)+n)
    (α : ℝ) (nz : σ≠0) (phys : PhysicalShapeRowSource σ α (F ∘ (e.symm : X → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (imm : ∀ x∈«D».domain,Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) x))
    (χ : X → ℝ) (cχ : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ) (oneχ : ∀ y,‖y‖<1 → χ y=1)
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    let anchor := (x₀,family.point x₀)
    let rank := Module.finrank ℂ (T.symbol basis anchor).mulVecLin.range
    ∃ (probe : Matrix (Fin rank) κ ℂ) (cols : Matrix I₀ (Fin rank) ℂ)
      (W : T.ImageWindow basis probe cols),∃ ε > (0:ℝ),∃ rad > (0:ℝ),ε≤rad/2 ∧
      (∀ x∈closedBall x₀ ε,NativeFiberSampling μ T.originalRate x (family.point x) T.domain support
        family.scale family.constant family.cutoff) ∧
      ∀ s : ℕ,∃ a₀ > (0:ℝ),a₀≤family.scale ∧ ∃ body : Set (X × Z),IsCompact body ∧ body⊆W.parameters ∧
        (∀ x∈closedBall x₀ ε,∀ a∈Icc (0:ℝ) a₀,∀ θ∈support,(x,family.point x+a • θ)∈body) ∧
        ∃ floor > (0:ℝ),(∀ p∈body,∀ i≤3*s+n,∀ j≤3*s+n,
            floor<|((i:ℝ)+1)*T.branchPlus basis p+((j:ℝ)+1)*T.branchMinus basis p|) ∧
          ∀ J L N : ℕ,∃ C > (0:ℝ),∃ P≥(0:ℝ),T.BufferCoefficientPrice basis probe cols s N body P ∧
            family.LatticeMetric basis probe cols ck χ s J L ε rad a₀ C V := by
  intro anchor rank
  have atAnchor := family.purchased.self_of_nhds
  obtain ⟨probe,cols,W,hit,read⟩ := T.exists_recursion_lattice_metric (Θ:=support) (V:=V) basis sub balance
    α nz phys imm χ cχ sχ oneχ anchor atAnchor.2.1
  obtain ⟨R,hR,inside⟩ := Metric.mem_nhds_iff.mp (W.openParameters.mem_nhds hit)
  let inner := ball anchor (R/2)
  let base := closedBall anchor (R/2)
  have bi : base⊆W.parameters := (closedBall_subset_ball (by linarith : R/2<R)).trans inside
  obtain ⟨rad,hr,consume⟩ := read base (isCompact_closedBall _ _) bi
  let graph := fun x : X => (x,family.point x)
  have atGraph : ContinuousAt graph x₀ := continuousAt_id.prodMk atAnchor.1
  have narrow := family.purchased.and (atGraph.eventually (ball_mem_nhds anchor (half_pos hR)))
  obtain ⟨δ,hδ,tube⟩ := Metric.mem_nhds_iff.mp narrow
  let ε := min (δ/2) (rad/2)
  let Xb := closedBall x₀ ε
  have ep : 0<ε := lt_min (half_pos hδ) (half_pos hr)
  have small : Xb⊆ball x₀ δ := closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ))
  let core := graph '' Xb
  have coreReg : ContinuousOn graph Xb := fun x hx => (continuousAt_id.prodMk (tube (small hx)).1.1).continuousWithinAt
  have compact : IsCompact core := (isCompact_closedBall _ _).image_of_continuousOn coreReg
  have ci : core⊆inner := by rintro _ ⟨x,hx,rfl⟩; exact (tube (small hx)).2
  have ratio : ∀ p∈core,T.originalRate p=quadraticSurd family.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact (tube (small hx)).1.2.2.1
  obtain ⟨δ₀,pos₀,guard⟩ := compact.exists_cthickening_subset_open isOpen_ball ci
  have inD : core⊆T.domain := ci.trans (ball_subset_closedBall.trans (bi.trans W.inside))
  obtain ⟨fee,hf,_,spectral⟩ := T.exists_surd_tubes basis sub core compact inD family.target ratio
  refine ⟨probe,cols,W,ε,ep,rad,hr,min_le_right _ _,fun x hx => (tube (small hx)).1.2.2.2,?_⟩
  intro s
  obtain ⟨δ₁,pos₁,floor,positive,margin⟩ := spectral s
  let d₀ := min δ₀ δ₁
  let body := cthickening d₀ core
  have within : body⊆base := (cthickening_mono (min_le_left _ _) core).trans (guard.trans ball_subset_closedBall)
  have lower p (hp : p∈body) := margin p (cthickening_mono (min_le_right _ _) core hp)
  obtain ⟨a₁,ha,fiber⟩ := exists_affine_section_tube Xb support ck family.point d₀ (lt_min pos₀ pos₁)
  let a₀ := min a₁ family.scale
  have maps (x : X) (hx : x∈Xb) (a : ℝ) (h : a∈Icc (0:ℝ) a₀) (θ : Z) (inS : θ∈support) :
      (x,family.point x+a • θ)∈body := fiber x hx a ⟨h.1,h.2.trans (min_le_left _ _)⟩ θ inS
  refine ⟨a₀,lt_min ha family.scale_pos,min_le_right _ _,body,compact.cthickening,within.trans bi,maps,
    floor,positive,fun p hp => (lower p hp).1,?_⟩
  intro J L N
  obtain ⟨C,hC,P,hP,jets,all⟩ := consume J s L N body compact.cthickening within (fun p hp => (lower p hp).2)
  refine ⟨C,hC,P,hP,jets,?_⟩
  intro G str a angle r d v b rd db b1 fast sites hz count weight cw moments rules R z p
  let key := fun (i : ↥sites) (θ : support) =>
    (PhysicalSiteSampling.center r i,family.point (PhysicalSiteSampling.center r i)+a • θ.val)
  have price (l : Slot sites count) : p l∈body :=
    maps (z l) (hz l.1.val l.1.property) a ⟨angle.1.le,angle.2⟩ _ ((R.rule l.1).node l.2).property
  have hd (l : Slot sites count) := W.inside (bi (within (price l)))
  refine ⟨hd,?_⟩
  intro θ t cap cap0 centers x hx ρ hρ im u w
  have inclusion : Xb⊆closedBall x₀ (rad/2) := closedBall_subset_closedBall (min_le_right _ _)
  exact all r d v b rd db b1 fast sites (fun i hi => inclusion (hz i hi)) count R key price
    (fun l => family.center (p l)) θ t cap cap0 centers x (inclusion hx) ρ hρ im u w

end OriginalLaw

section IntrinsicMark

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] {x₀ : E n} {z₀ : Z}
variable {ξ : E n × Z → StrongDual ℝ (E n)} {μ : Measure Z} [μ.IsAddHaarMeasure]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (c : KernelAtlasChart «D».row («D».row x₀).ker x₀) (basis : Module.Basis κ ℝ («D».row x₀).ker)

/-- The full eigenframe solver can also be read on the field's existing
Hessian. There is no new interpolating matrix in this conclusion. -/
theorem NativeAngularField.irrational_two_rows
    (G : NativeAngularField «D» std (fderiv ℝ «D».row) ξ (x₀,z₀)) (p : X × Z) (hp : p∈G.guard)
    (irr : Irrational (G.ordinaryRate p)) (d : ℕ) (m : ℝ) (hm : 0<m) :
    let raw := nativePhysicalPair «D».stress («D».metric p.1) std («D».row p.1) (fderiv ℝ «D».row p.1)
      (ξ p) (G.right p) (G.left p)
    let U := sqrtWeightedColumns (phaseImaginaryWeight (G.hessian p)) raw.1
    let K := twoColumnOperator_isHermitian U
    let V := K.eigenvectorUnitary
    let W := Vᴴ*U
    let eigen := fun i => (K.eigenvalues i:ℂ)
    ∀ f g : MvPolynomial I₀ ℂ,f.totalDegree≤d+1 → g.totalDegree≤d+1 →
      ∃ hd : gaussianPolynomialDerivative m (W.col 0) g-gaussianPolynomialDerivative m (W.col 1) f∈
        restrictTotalDegree I₀ ℂ d,
        let Y := (finiteDiagonalCurlInverse d m eigen ⟨_,hd⟩).val
        ∃ A : MvPolynomial I₀ ℂ,Y.totalDegree≤d ∧ A.totalDegree≤d+2 ∧
          gaussianPolynomialDerivative m (W.col 0) A-gaussianPolynomialAdjoint m (W.col 0) Y=f ∧
          gaussianPolynomialDerivative m (W.col 1) A-gaussianPolynomialAdjoint m (W.col 1) Y=g := by
  intro raw U K V W eigen
  have sm := G.physical p hp
  have gram : twoColumnGram U=phaseRowGram raw.1 raw.2 :=
    sqrtWeightedColumns_gram_eq_phaseRowGram (G.hessian p) _ _ sm.2.2.1 sm.2.2.2.1 sm.2.2.2.2.1.posSemidef
  have pos : (twoColumnGram U).PosDef := gram.symm ▸ sm.2.2.2.2.2.2.1
  exact finite_two_row_transport U pos d m hm (fun a _ => physical_shifted_eigenvalue_sum_ne_zero U pos irr a)

/-- For a general Haar crossing fix the kernel chart and its image
section first. A single genuine irrational center can then be found
on the original fiber in any requested neighborhood. At each order
a whole compact ball around that mark has nonzero shifted denominators. -/
theorem NativeAngularGround.exists_ordinary_irrational_family
    (G : NativeAngularGround «D» std (fderiv ℝ «D».row) ξ μ (x₀,z₀))
    (ord : ∀ p∈G.guard,Module.finrank ℝ (mixedStressPencil «D».stress («D».row p.1) (ξ p)).ker=2)
    (sub : c.domain⊆«D».domain) (balance : Module.finrank ℝ S=Module.finrank ℝ (E k)+n) :
    let T := G.toNativeAngularField.ordinaryMaterial c ord
    let rank := Module.finrank ℂ (T.symbol basis (x₀,z₀)).mulVecLin.range
    ∃ (probe : Matrix (Fin rank) κ ℂ) (cols : Matrix I₀ (Fin rank) ℂ) (W : T.ImageWindow basis probe cols),
      ∀ O∈𝓝 (x₀,z₀),∃ z : Z,(x₀,z)∈O ∩ W.parameters ∧ Irrational (T.originalRate (x₀,z)) ∧
        ∀ s : ℕ,∃ rad > (0:ℝ),closedBall (x₀,z) rad⊆W.parameters ∧
          ∀ p∈closedBall (x₀,z) rad,T.Divisors basis s p := by
  intro T rank
  have starter : (x₀,z₀)∈T.domain := ⟨G.anchor,c.center_mem⟩
  obtain ⟨probe,cols,W,hit⟩ := T.exists_imageWindow basis sub balance (x₀,z₀) starter
  refine ⟨probe,cols,W,?_⟩
  intro O hO
  obtain ⟨z,hz,irr⟩ := G.exists_irrational_near (O ∩ W.parameters) (inter_mem hO (W.openParameters.mem_nhds hit))
  have irr' : Irrational (T.originalRate (x₀,z)) := irr
  refine ⟨z,hz.2,irr',?_⟩
  intro s
  let K := ({(x₀,z)} : Set (X × Z))
  have ki : K⊆W.parameters := singleton_subset_iff.mpr hz.2.2
  have nonzero p (hp : p∈K) : T.Divisors basis s p := by
    have eq := mem_singleton_iff.mp hp
    subst p
    exact T.divisors_of_irrational basis sub _ (W.inside hz.2.2) irr' s
  obtain ⟨Q,m,hm,op,inner,small,fees⟩ := T.exists_divisor_collar basis sub W.parameters K W.openParameters
    W.inside isCompact_singleton ki s nonzero
  obtain ⟨r,hr,«near»⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (inner (mem_singleton _)))
  have inside : closedBall (x₀,z) (r/2)⊆Q := (closedBall_subset_ball (half_lt_self hr)).trans «near»
  refine ⟨r/2,half_pos hr,inside.trans small,?_⟩
  intro p hp i hi j hj
  exact abs_pos.mp (hm.trans (fees p (inside hp) i hi j hj))

end IntrinsicMark

section Installed

variable {r : ℕ} {P K κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]
variable {x₀ : E n} («D») (c : KernelAtlasChart «D».row («D».row x₀).ker x₀)
variable {ν : Type*} [Fintype ν] [DecidableEq ν] (basis : Module.Basis ν ℝ («D».row x₀).ker)

/-- Start at the installed cubic center, before the sheet, its native
source dimension, the two-column phase or the ordinary image section is
chosen. Every emitted lattice uses this actual elected cell and law. -/
theorem exists_original_ordinary_lattice (hr : 4≤r) (hx₀ : x₀∈«D».domain) (sub : c.domain⊆«D».domain)
    (balance : Module.finrank ℝ S=Module.finrank ℝ (E k)+n)
    (s : NativeCubicCenter r «D».stress («D».metric x₀) std («D».row x₀) (fderiv ℝ «D».row x₀) P K κ)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X (TangentSpace 𝓘(ℝ,X) : M → Type _))
    (base : X → M) (regular : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ base)
    (law : ∀ d,Measure (NativeMarkSource r d)) (haar : ∀ d,(law d).IsAddHaarMeasure)
    (B : ∀ d,Set (NativeMarkSource r d)) (compact : ∀ d,IsCompact (B d))
    (α : ℝ) (nz : σ≠0) (phys : PhysicalShapeRowSource σ α (F ∘ (e.symm : X → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (imm : ∀ x∈«D».domain,Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) x))
    (χ : X → ℝ) (cχ : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ) (oneχ : ∀ y,‖y‖<1 → χ y=1)
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ (A : NativeMarkedCell r X P X S (E k) I₀) (op : IsOpen A.guard) (sm : A.smoothOnGuard)
      (hit : A.works «D».stress («D».metric x₀) std s (law A.d) (B A.d) («D».nativeChartJet x₀)),
      let T := originalCellRecursionMaterial «D» hx₀ c s A op sm hit
      letI : (law A.d).IsAddHaarMeasure := haar A.d
      ∃ family : OrdinaryAngularSection T (law A.d) (B A.d),
        family.point=(fun x => A.sectionPoint («D».nativeChartJet x)) ∧ family.target=A.surd ∧
        family.scale=A.scale ∧ family.constant=A.constant ∧ family.cutoff=A.cutoff ∧
        let anchor := (x₀,family.point x₀)
        let rank := Module.finrank ℂ (T.symbol basis anchor).mulVecLin.range
        ∃ (probe : Matrix (Fin rank) ν ℂ) (cols : Matrix I₀ (Fin rank) ℂ) (W : T.ImageWindow basis probe cols),
          ∃ ε > (0:ℝ),∃ rad > (0:ℝ),ε≤rad/2 ∧
          (∀ x∈closedBall x₀ ε,NativeFiberSampling (law A.d) T.originalRate x (A.sectionPoint («D».nativeChartJet x))
            T.domain (B A.d) A.scale A.constant A.cutoff) ∧
          ∀ order : ℕ,∃ a₀ > (0:ℝ),a₀≤A.scale ∧ ∃ body : Set (X × NativeMarkSource r A.d),
            IsCompact body ∧ body⊆W.parameters ∧
            (∀ x∈closedBall x₀ ε,∀ a∈Icc (0:ℝ) a₀,∀ θ∈B A.d,
              (x,A.sectionPoint («D».nativeChartJet x)+a • θ)∈body) ∧
            ∃ floor > (0:ℝ),(∀ p∈body,∀ i≤3*order+n,∀ j≤3*order+n,
              floor<|((i:ℝ)+1)*T.branchPlus basis p+((j:ℝ)+1)*T.branchMinus basis p|) ∧
              ∀ J L N : ℕ,∃ C > (0:ℝ),∃ price≥(0:ℝ),T.BufferCoefficientPrice basis probe cols order N body price ∧
                family.LatticeMetric basis probe cols (compact A.d) χ order J L ε rad a₀ C V := by
  have dim : Module.finrank ℝ S=Module.finrank ℝ (E k)+Module.finrank ℝ X := by
    simpa only [finrank_euclideanSpace_fin] using balance
  obtain ⟨A,op,sm,hit,family,hz,hq,hs,hC,hN⟩ :=
    exists_originalCell_recursion_section «D» hx₀ c s hr dim g base regular law haar B compact
  letI : (law A.d).IsAddHaarMeasure := haar A.d
  refine ⟨A,op,sm,hit,family,hz,hq,hs,hC,hN,?_⟩
  obtain ⟨probe,cols,W,ε,ep,rad,rp,er,push,all⟩ := family.exists_affine_lattice basis (compact A.d)
    sub balance α nz phys imm χ cχ sχ oneχ V
  refine ⟨probe,cols,W,ε,ep,rad,rp,er,?_,?_⟩
  · simpa only [hz,hs,hC,hN] using push
  · intro order
    obtain ⟨a₀,ha,cap,body,cb,wb,keys,floor,hf,avoid,run⟩ := all order
    exact ⟨a₀,ha,hs ▸ cap,body,cb,wb,by simpa only [hz] using keys,floor,hf,avoid,run⟩

end Installed
end CriticalEmbedding.Endpoint
end
