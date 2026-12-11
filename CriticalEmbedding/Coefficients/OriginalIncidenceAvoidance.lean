import CriticalEmbedding.Coefficients.NonpolarIncidenceCharts
import CriticalEmbedding.Coefficients.RelativeManifoldAvoidance
import CriticalEmbedding.Coefficients.FullEnergyRegularLocus
import CriticalEmbedding.Coefficients.NativeEquatorialFibers

/-! General position across all energy, projective and residual charts of
the original nonpolar marked incidence, with the polynomial value on
the prescribed small or enlarged slice. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ClosedIncidence
open scoped ContDiff Topology BigOperators Classical InnerProductSpace

/-- Restrict an actual product chart to the subspace described there by
the vanishing of its second coordinate. The inverse outside the chart
target is extended by the specified point of the subspace. -/
private def zeroSliceChart {Z L N : Type*} [TopologicalSpace Z] [TopologicalSpace L]
    [TopologicalSpace N] [Zero N] (e : OpenPartialHomeomorph Z (L×N)) (S : Set Z) (p : S)
    (read : ∀ z∈e.source,z∈S ↔ (e z).2=0) : OpenPartialHomeomorph S L := by
  classical
  let V : Set L := {l | (l,0)∈e.target}
  let back (l : L) : S := if h : l∈V then ⟨e.symm (l,0),(read _ (e.map_target h)).mpr
    (congrArg Prod.snd (e.right_inv h))⟩ else p
  have recover (l : L) (hl : l∈V) : (back l).val=e.symm (l,0) := by simp only [back,dif_pos hl]
  have decode (z : S) (hz : z.val∈e.source) : ((e z.val).1,0)=e z.val :=
    Prod.ext rfl ((read z.val hz).mp z.property).symm
  refine {
    toFun := fun z => (e z.val).1
    invFun := back
    source := Subtype.val ⁻¹' e.source
    target := V
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage (continuous_id.prodMk continuous_const)
    map_source' := ?_
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_
  }
  · intro z hz
    change ((e z.val).1,0)∈e.target
    rw [decode z hz]
    exact e.map_source hz
  · intro l hl
    change (back l).val∈e.source
    rw [recover _ hl]
    exact e.map_target hl
  · intro z hz
    have inside : (e z.val).1∈V := (decode z hz).symm ▸ e.map_source hz
    exact Subtype.ext ((recover _ inside).trans (by rw [decode z hz,e.left_inv hz]))
  · intro l hl
    rw [recover _ hl]
    exact congrArg Prod.fst (e.right_inv hl)
  · exact continuous_fst.continuousOn.comp (e.continuousOn.comp continuous_subtype_val.continuousOn
      (mapsTo_preimage _ _)) (mapsTo_univ _ _)
  · apply continuousOn_iff_continuous_domRestrict.mpr
    apply Continuous.subtype_mk
    let coord (l : V) := (l.val,(0:N))
    have cc : Continuous coord := continuous_subtype_val.prodMk continuous_const
    exact (e.symm.continuousOn.comp_continuous cc (fun l => l.property)).congr (fun l => (recover _ l.property).symm)

private theorem zeroSliceChart_back {Z L N : Type*} [TopologicalSpace Z] [TopologicalSpace L]
    [TopologicalSpace N] [Zero N] (e : OpenPartialHomeomorph Z (L×N)) (S : Set Z) (p : S)
    (read : ∀ z∈e.source,z∈S ↔ (e z).2=0) (l : L) (hl : (l,0)∈e.target) :
    ((zeroSliceChart e S p read).symm l).val=e.symm (l,0) := by
  classical
  let chart := zeroSliceChart e S p read
  have source : (chart.symm l).val∈e.source := chart.map_target (show l∈chart.target from hl)
  have first : (e (chart.symm l).val).1=l := chart.right_inv (show l∈chart.target from hl)
  have second := (read _ source).mp (chart.symm l).property
  exact (e.left_inv source).symm.trans (congrArg e.symm (Prod.ext first second))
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
  (ε : ℝ) {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (x : M) (s : Icc lo hi) {J : Type*} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => (fun a : Angles => (Hold (x,a,s)).ker)
local notation "Rows" => (fun _ : Angles => originalMaskedOptional «D» raw z sf ds x)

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
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x, v, s.val) : Host))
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
variable (pol : P →L[ℝ] (J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))
local notation "Bad" => exceptionalOriginalSet (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

/-- The exact marked equations with a specified linear polynomial
parameter. Norm constraints are carried by the sphere subtype. -/
def originalMarkedSlice : Set ((SphereFam×P)×Marks) :=
  {q | (∀ i,q.1.1.val i-q.2.val.2.2 i (q.1.1.val i)≠0) ∧ RootAt q.1.1.val (pol q.1.2) q.2}

local notation "Slice" => originalMarkedSlice (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

/-- Counted charts for the exceptional subset of the *whole* marked
incidence. The hemisphere, projector and implicit-function changes are
composed before restricting the normal coordinate to zero. -/
theorem original_marked_slice_chart_cover
    (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols) :
    locallyCoveredBad (Slice pol) {q | (q.val.1.1.val,q.val.1.2)∈Bad pol} (n+6-(n+1-n/20)) := by
  classical
  intro p
  let basis := Module.finBasisOfFinrankEq ℝ (Nrm x)
    (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
  let a := p.val.1.1
  let u := p.val.1.2
  let μ := p.val.2
  let A := energyProductHemisphere R hR a
  obtain ⟨idx,hm⟩ := originalProjectorChart_covers z.oldRows basis μ
  let M₀ := originalProjectorChart z.oldRows basis idx
  let k := M₀.symm μ
  let Tg := EnergyTangentProduct a.val
  let ZZ := (Tg×P)×Model
  let coords : OpenPartialHomeomorph ((SphereFam×P)×Marks) ZZ :=
    (A.symm.prod (OpenPartialHomeomorph.refl P)).prod M₀.symm
  have aZero : A.symm a=0 := by
    exact (congrArg A.symm (energyChart_center R hR a)).symm.trans (A.left_inv (mem_univ _))
  have inA : a∈A.target := (congrArg (fun q : SphereFam => q∈A.target) (energyChart_center R hR a)).mp
    (A.map_source (mem_univ (0:Tg)))
  have atP : p.val∈coords.source := ⟨⟨inA,mem_univ _⟩,hm⟩
  have valP : coords p.val=((0,u),k) := Prod.ext (Prod.ext aZero rfl) rfl
  let InChart := chartNonpolarIncidence (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R a basis pol idx
  have read (v : (SphereFam×P)×Marks) (hv : v∈coords.source) : v∈Slice pol ↔ coords v∈InChart := by
    have va : energyHemisphereFamily R a.val (A.symm v.1.1)=v.1.1.val := congrArg (fun a₀ : SphereFam => a₀.val) (A.right_inv hv.1.1)
    have vk := M₀.right_inv hv.2
    change _ ↔ M₀.symm v.2∈M₀.source ∧
      (∀ i,energyHemisphereFamily R a.val (A.symm v.1.1) i-(M₀ (M₀.symm v.2)).val.2.2 i
        (energyHemisphereFamily R a.val (A.symm v.1.1) i)≠0) ∧
      RootAt (energyHemisphereFamily R a.val (A.symm v.1.1)) (pol v.1.2) (M₀ (M₀.symm v.2))
    rw [va,vk]
    exact ⟨fun h => ⟨M₀.map_target hv.2,h⟩,fun h => h.2⟩
  have hit : ((0,u),k)∈InChart := by
    rw [← valP]
    exact (read _ atP).mp p.property
  obtain ⟨fr,O,H,openV,zeroV,_,ident,cover⟩ := nonpolar_exceptional_chart_cover (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a basis pol idx metric hn hR κ frames hf hsol u k hit
  let L := (fderiv ℝ (nonpolarChartEquations (f := f) «D» raw z sf ds x s c b R a basis pol idx fr) ((0,u),k)).toLinearMap.ker
  let e := coords.trans H.chart
  have eq (v) (hv : v∈e.source) : v∈Slice pol ↔ (e v).2=0 :=
    (read v hv.1).trans (ident _ hv.2)
  let chart := zeroSliceChart e (Slice pol) p eq
  have hpChart : p∈chart.source := ⟨atP, by change coords p.val ∈ H.chart.source; rw [valP]; exact H.center⟩
  have o := cover.local_image chart.open_target (id : L → L) contDiffOn_id
  apply local_cover_in_coordinates p chart hpChart
  apply o.mono
  · intro v h
    have ht : (v,0)∈e.target := h.1
    have back := zeroSliceChart_back e (Slice pol) p eq v ht
    refine ⟨v,⟨⟨ht.1,?_⟩,h.1⟩,rfl⟩
    change (energyHemisphereFamily R a.val (H.chart.symm (v,0)).1.1, (H.chart.symm (v,0)).1.2) ∈ Bad pol
    have same : ((chart.symm v).val.1.1.val, (chart.symm v).val.1.2) =
        (energyHemisphereFamily R a.val (H.chart.symm (v,0)).1.1, (H.chart.symm (v,0)).1.2) :=
      congrArg (fun q : (SphereFam×P)×Marks => (q.1.1.val,q.1.2)) back
    rw [← same]
    exact h.2
  · rintro _ ⟨v,⟨_,hv⟩,rfl⟩
    exact hv
  · exact fun _ h => h

private theorem locallyCoveredBad.homeomorph {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {S : Set Y} {T : Set Z} {b : ℕ} (chart : locallyCoveredBad Z T b) (h : Y ≃ₜ Z)
    (reads : ∀ y,y∈S ↔ h y∈T) : locallyCoveredBad Y S b := by
  intro y
  obtain ⟨k,e,hy,cover⟩ := chart (h y)
  let u := h.toOpenPartialHomeomorph.trans e
  refine ⟨k,u,⟨mem_univ _,hy⟩,cover.mono ?_ ?_ (fun _ h => h)⟩
  · intro v hv
    refine ⟨hv.1.1,?_⟩
    have p := (reads (u.symm v)).mp hv.2
    change h (h.symm (e.symm v))∈T at p
    simpa only [Homeomorph.apply_symm_apply] using p
  · intro v hv
    exact ⟨hv,mem_univ _⟩

private theorem physical_marked_eq (A : OldLine n → EnergyColumnSpace (Nrm x)) (u : Pol) (μ : Marks) :
    RootAt A u μ ↔ ∀ Q∈K μ.val.1,μ.val.2.1 (sectionValue z.oldRows Rows c μ.val.1 A u Q)=0 := by
  let B (i : OldLine n) := (energyColumnEquiv (V := Nrm x)).symm (A i)
  have recover : (fun i => fourEnergyColumns (B i))=A := funext fun i => (energyColumnEquiv (V := Nrm x)).apply_symm_apply _
  have eq (Q : Old x) := original_sectionValue «D» raw z sf ds x c μ.val.1 B u Q
  constructor
  · intro h Q hQ
    rw [←recover,eq]
    exact h Q hQ
  · intro h Q hQ
    have value := h Q hQ
    rw [←recover,eq] at value
    exact value

private def toOriginalIncidence (p : Slice pol) : EnergyInc := by
  refine ⟨(p.val.2,p.val.1.1.val,pol p.val.1.2),fun i => ⟨p.val.1.1.property i,p.property.1 i⟩,?_⟩
  exact (physical_marked_eq (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c _ _ _).mp p.property.2

private theorem continuous_toOriginalIncidence :
    Continuous (toOriginalIncidence (n := n) (M := M) (f := f) (code := code) (P := P) «D» raw z m ρ sf θ d ds δ C ε x s c R pol) := by
  apply Continuous.subtype_mk
  have cp : Continuous (fun y : Slice pol => y.val.1) := continuous_fst.comp continuous_subtype_val
  exact (continuous_snd.comp continuous_subtype_val).prodMk
    ((continuous_subtype_val.comp (continuous_fst.comp cp)).prodMk (pol.continuous.comp (continuous_snd.comp cp)))

private def fromOriginalIncidence (p : EnergyInc) (u : P) (eq : pol u=p.val.2.2) : Slice pol := by
  let v : SphereFam := ⟨p.val.2.1,fun i => (p.property.1 i).1⟩
  refine ⟨((v,u),p.val.1),fun i => (p.property.1 i).2,?_⟩
  apply (physical_marked_eq (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c v.val (pol u) p.val.1).mpr
  rw [eq]
  exact p.property.2

private theorem locallyCoveredBad.congr_top {Y : Type*} {t₁ t₂ : TopologicalSpace Y} (h : t₁ = t₂)
    {S : Set Y} {b : ℕ} (c : @locallyCoveredBad Y t₁ S b) : @locallyCoveredBad Y t₂ S b :=
  h ▸ c

private theorem pi_top_eq_normed_top {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] :
    (Pi.topologicalSpace : TopologicalSpace (∀ i, F i)) =
      (Pi.normedAddCommGroup (G := F)).toUniformSpace.toTopologicalSpace := by
  let tN : TopologicalSpace (∀ i, F i) := (Pi.normedAddCommGroup (G := F)).toUniformSpace.toTopologicalSpace
  apply le_antisymm
  · intro s hs
    have hball : ∀ a ∈ s, ∃ ε > 0, ∀ b, (∀ j, dist (b j) (a j) < ε) → b ∈ s := by
      letI : NormedAddCommGroup (∀ i, F i) := Pi.normedAddCommGroup (G := F)
      intro a ha
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hs a ha
      exact ⟨ε, hε, fun b hb => hsub ((dist_pi_lt_iff hε).mpr hb)⟩
    exact (@isOpen_iff_forall_mem_open (∀ i, F i) Pi.topologicalSpace s).mpr fun a ha => by
      obtain ⟨ε, hε, hsub⟩ := hball a ha
      exact ⟨Set.univ.pi fun j => Metric.ball (a j) ε,
        fun b hb => hsub b fun j => hb j (Set.mem_univ j),
        isOpen_set_pi Set.finite_univ fun j _ => Metric.isOpen_ball,
        fun j _ => Metric.mem_ball_self hε⟩
  · change tN ≤ Pi.topologicalSpace
    rw [← @continuous_id_iff_le (∀ i, F i) tN Pi.topologicalSpace]
    letI : NormedAddCommGroup (∀ i, F i) := Pi.normedAddCommGroup (G := F)
    exact continuous_pi fun j =>
      Metric.continuous_iff.mpr fun a ε hε =>
        ⟨ε, hε, fun b hb => by
          rw [dist_eq_norm]
          exact (norm_le_pi_norm (b - a) j).trans_lt (by simpa only [dist_eq_norm] using hb)⟩

local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)
local notation "Pzero" => (Fin 0 → ℝ)
local notation "Zer" => (0 : Pzero →L[ℝ] Pol)
local notation "BadPol" => exceptionalOriginalSet (n := n) (M := M) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R IdP
local notation "BadZero" => exceptionalOriginalSet (n := n) (M := M) (f := f) (code := code) (P := Pzero) «D» raw z m ρ sf θ d ds δ C ε x s c R Zer
local notation "SlicePol" => originalMarkedSlice (n := n) (M := M) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R IdP
local notation "SliceZero" => originalMarkedSlice (n := n) (M := M) (f := f) (code := code) (P := Pzero) «D» raw z m ρ sf θ d ds δ C ε x s c R Zer
local notation "ToIncZero" => toOriginalIncidence (n := n) (M := M) (f := f) (code := code) (P := Pzero) «D» raw z m ρ sf θ d ds δ C ε x s c R Zer
local notation "FromIncZero" => fromOriginalIncidence (n := n) (M := M) (f := f) (code := code) (P := Pzero) «D» raw z m ρ sf θ d ds δ C ε x s c R Zer

/-- Coordinates that carry the original polynomial and mark unchanged. -/
def markedLargeHomeomorph : EnergyInc ≃ₜ SlicePol where
  toFun y := ⟨((⟨y.val.2.1,fun i => (y.property.1 i).1⟩,y.val.2.2),y.val.1),
    fun i => (y.property.1 i).2,
    (physical_marked_eq (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c _ _ _).mpr y.property.2⟩
  invFun p := ⟨(p.val.2,p.val.1.1.val,p.val.1.2),
    fun i => ⟨p.val.1.1.property i,p.property.1 i⟩,
    (physical_marked_eq (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c _ _ _).mp p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (incidenceEnergyParameter_continuous (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R).prodMk
      (continuous_fst.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    have cp : Continuous (fun y : SlicePol => y.val.1) := continuous_fst.comp continuous_subtype_val
    exact (continuous_snd.comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp cp)).prodMk (continuous_snd.comp cp))

/-- The true zero-polynomial subspace corresponds to a zero-dimensional
linear parameter. The inclusion of that subspace retains its mark. -/
def markedSmallHomeomorph : SmallInc ≃ₜ SliceZero where
  toFun y := FromIncZero y.val 0 y.property.symm
  invFun p := ⟨ToIncZero p,rfl⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl y.property.symm)
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h := (incidenceEnergyParameter_continuous (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R).comp
      (continuous_subtype_val : Continuous (Subtype.val : SmallInc → EnergyInc))
    exact ((continuous_fst.comp h).prodMk continuous_const).prodMk
      (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val : Continuous (Subtype.val : SmallInc → EnergyInc))))
  continuous_invFun := (continuous_toOriginalIncidence (P := Pzero) (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R Zer).subtype_mk _

/-- Uniform relative removal of the actual exceptional inverse images
on both sides of the zero-polynomial inclusion. The source compactum
and its arbitrary incoming continuous trace are unchanged. -/
theorem original_nonpolar_relative_avoidance
    (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (L : Set X) (compact : IsCompact L) (src : smoothImagesIn L univ (fun d => d<n+6-(n+1-n/20)))
    (B : Set L) (hB : IsClosed B) :
    let large : Set EnergyInc := {y | (y.val.2.1,y.val.2.2)∈BadPol}
    let small : Set SmallInc := {y | (y.val.val.2.1,y.val.val.2.2)∈BadPol}
    (∀ F : C(L,SmallInc),(∀ t∈B,F t∉small) →
      ∃ G : C(L,SmallInc),Nonempty (F.HomotopyRel G B) ∧ ∀ t,G t∉small) ∧
    (∀ F : C(L,EnergyInc),(∀ t∈B,F t∉large) →
      ∃ G : C(L,EnergyInc),Nonempty (F.HomotopyRel G B) ∧ ∀ t,G t∉large) := by
  intro large small
  obtain ⟨_,cl,cs⟩ := energy_exceptional_closed_on_small_and_marked (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
    metric hn inj κ frames hR hf hsol
  let smallChart := markedSmallHomeomorph (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
  let largeChart := markedLargeHomeomorph (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
  have hs := original_marked_slice_chart_cover (P := Pzero) (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R Zer
    metric hn inj κ frames hR hf hsol
  have hl := original_marked_slice_chart_cover (P := Pol) (n := n) (M := M) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R IdP
    metric hn inj κ frames hR hf hsol
  have same : ∀ t, t ∈ small ↔ ((smallChart t).val.1.1.val,(smallChart t).val.1.2)∈BadZero := by
    intro t
    change (t.val.val.2.1,t.val.val.2.2)∈BadPol ↔ (t.val.val.2.1,(0:Pzero))∈BadZero
    have e (v : Pol) (h : v=0) : (t.val.val.2.1,v)∈BadPol ↔
        (t.val.val.2.1,(0:Pzero))∈BadZero := by subst v; rfl
    exact e _ t.property
  constructor
  · intro F clean
    have hs' := locallyCoveredBad.congr_top
      (congrArg (fun t => @instTopologicalSpaceSubtype ((SphereFam × Pzero) × Marks) (· ∈ SliceZero)
        (@instTopologicalSpaceProd (SphereFam × Pzero) Marks (@instTopologicalSpaceProd SphereFam Pzero _ t) _))
        (pi_top_eq_normed_top (ι := Fin 0) (F := fun _ => ℝ)).symm) hs
    obtain ⟨G,H,_,avoid⟩ := relative_manifold_avoidance L compact src small cs (hs'.homeomorph smallChart same)
      B hB F clean univ isOpen_univ (fun _ => mem_univ _)
    exact ⟨G,H,avoid⟩
  · intro F clean
    have hl' := locallyCoveredBad.congr_top
      (congrArg (fun t => @instTopologicalSpaceSubtype ((SphereFam × Pol) × Marks) (· ∈ SlicePol)
        (@instTopologicalSpaceProd (SphereFam × Pol) Marks (@instTopologicalSpaceProd SphereFam Pol _ t) _))
        (pi_top_eq_normed_top (ι := J) (F := fun _ => Old x →L[ℝ] Nrm x)).symm) hl
    obtain ⟨G,H,_,avoid⟩ := relative_manifold_avoidance L compact src large cl (hl'.homeomorph largeChart (fun _ => Iff.rfl))
      B hB F clean univ isOpen_univ (fun _ => mem_univ _)
    exact ⟨G,H,avoid⟩

#print axioms original_marked_slice_chart_cover
#print axioms markedSmallHomeomorph
#print axioms original_nonpolar_relative_avoidance

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
