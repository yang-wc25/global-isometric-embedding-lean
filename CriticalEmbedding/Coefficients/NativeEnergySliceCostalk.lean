import CriticalEmbedding.Coefficients.FullEnergyRegularLocus
import CriticalEmbedding.Coefficients.NativeGoodPairSequence
import CriticalEmbedding.Coefficients.RealizedSlicePatches

/-! Local integral homology of the actual small-to-large inclusion on the
retained energy parameters. The same residual of the full Fourier system
is read in both the tangent product and its zero-polynomial slice. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open CategoryTheory CategoryTheory.Limits HomologicalComplex ColorCarrier ColorCarrier.RelativeDisks
  ColorCarrier.SingularCone SingularChainComparison SupportedSingular SingularSubdivision.Realization
open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ClosedIncidence
open ColorCarrier.SingularCone SingularSubdivision
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk LocalRelativeHomology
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

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi)
  {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => (fun α : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,α,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

variable (R : OldLine n → ℝ)
local notation "SphereFam" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Marks" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
local notation "EnergyInc" => NonpolarIncidence (E := Nrm x) (SparseIntegerCharacters.oldRows z) K Rows c R
local notation "SmallInc" => {y : EnergyInc // Prod.snd (Prod.snd (Subtype.val y))=0}
local notation "Bad" => exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)

local notation "SmallBad" => ({a : SphereFam | (Subtype.val a,(0:Pol))∈Bad IdP})
local notation "LargeBad" => ({p : SphereFam×Pol | (Subtype.val (Prod.fst p),Prod.snd p)∈Bad IdP})
local notation "RetainedSmall" => ((SmallBad)ᶜ : Set SphereFam)
local notation "RetainedLarge" => ((LargeBad)ᶜ : Set (SphereFam × Pol))

local notation "SmallG" => prescribedSmallGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "LargeG" => prescribedEnergyGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R IdP
local notation "ZeroG" => ({v : LargeG | Prod.snd (Subtype.val v)=0})

local notation "SmG" => ((Subtype.val : ↥RetainedSmall → SphereFam) ⁻¹' SmallG)
local notation "LgG" => ((Subtype.val : ↥RetainedLarge → SphereFam×Pol) ⁻¹' LargeG)
local notation "smallToBig" => deletedAmbientInclusion (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "AtMark" => fullEnergyMarkedRoot (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Compression" => fullEnergyCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c

/-- The germ of the ambient component of the original pair arrow. -/
def energySliceGerm (q : ↥RetainedSmall) : Germ SmG LgG q (smallToBig q) where
  f := smallToBig
  domain := univ
  near := univ_mem
  continuousOn := (smallToBig).hom.continuous.continuousOn
  center := rfl
  preserves := fun _ _ h => h

local notation "nativeGerm" => energySliceGerm (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

theorem energySliceGerm_original (q : ↥RetainedSmall) :
    (nativeGerm q).f = TopPair.Hom.fst (nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R) := rfl

local notation "Mod" => ProjectorModel n (n-1)
local notation "Fr" => (Fin (2*n-1) → HeldChartMark E₀ (n/20) → StressCoordinateModel n)
local notation "Host" => HeldChartMark E₀ (n/20)

abbrev retainedSliceFrameData (k : ProjectorModel n (n-1))
    (fr : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n) : Prop :=
  ∃ U : Set Host, IsOpen U ∧ (extChartAt I₀ x x,k.1,s.val)∈U ∧
    (∀ j,ContDiffOn ℝ ∞ (fr j) U) ∧
    (∀ y∈U,LinearIndependent ℝ (fun j => fr j y) ∧ Submodule.span ℝ (range fun j => fr j y)=
      (nativeIntegerHeldChart (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) b x «D» raw z m ρ θ d ds δ C ε y).toLinearMap.ker) ∧
    (∀ i,ContDiffOn ℝ ∞ (frameOptionalRow (I := I₀) «D» raw z sf ds b x fr i) U)

local notation "FrData" => retainedSliceFrameData (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s b

abbrev retainedOpenSlicePatches (q : ↥RetainedSmall) : Prop :=
  ∀ (N : Neighborhood q) (V : Neighborhood (smallToBig q)),
    ∃ (U : Set ↥RetainedSmall) (T : Set ↥RetainedLarge),IsOpen U ∧ q∈U ∧ U⊆N.val ∧
      IsOpen T ∧ smallToBig q∈T ∧ T⊆V.val ∧ ∃ cut : MapsTo smallToBig U T,
      ∀ k,IsIso ((integral k).map (NormalSlicePatches.onPatch (smallToBig).hom
        (show MapsTo smallToBig SmG LgG from fun _ h => h) cut))

local notation "patches" => retainedOpenSlicePatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

private theorem transportSliceReadings {A B C D₁ X Y Z : Type*}
    [Add A] [Add B] [Add C] [Add D₁] [Add X] [Add Y] [Add Z]
    (u : A ≃+ X) (v : B ≃+ Y) (l : C ≃+ X) (r : D₁ ≃+ Y)
    (f₀ : A → B) (h : C → D₁) (j : X → Y)
    (s₀ : C ≃+ Z) (t : D₁ ≃+ Z)
    (small : ∀ w, v (f₀ w) = j (u w)) (large : ∀ w, r (h w) = j (l w))
    (reading : ∀ w, t (h w) = s₀ w) :
    ∃ (sIso : A ≃+ Z) (lIso : B ≃+ Z), ∀ w, lIso (f₀ w) = sIso w := by
  refine ⟨(u.trans l.symm).trans s₀, (v.trans r.symm).trans t, ?_⟩
  intro w
  change t (r.symm (v (f₀ w))) = s₀ (l.symm (u w))
  have eq : r.symm (v (f₀ w)) = h (l.symm (u w)) := by
    apply r.injective
    rw [r.apply_symm_apply, small, large, l.apply_symm_apply]
  exact (congrArg t eq).trans (reading _)

/-- In every degree the actual map between retained costalks is read as
the identity in the common normal pair. The normal dimension is the one
computed from the held rows and the original angular and line marks. -/
theorem retained_energy_slice_read_with_frame_and_open
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (q : ↥RetainedSmall) (bad : q∉SmG) :
    ∃ (mark : Marks) (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (idx : ProjectorChartIndex n (n-1) (Nrm x))
      (k₀ : Mod) (fr : Fr) (Z : RegularProjectionGerm
        (spherePolynomialEquation (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (f := f) «D» raw z sf ds x s c b R q.val basis idx.pivot fr) (0,(0:Pol)) k₀),
      AtMark q.val.val 0 mark ∧ k₀∈(originalProjectorChart (SparseIntegerCharacters.oldRows z) basis idx).source ∧
      chartMark (SparseIntegerCharacters.oldRows z) basis idx.pivot k₀=mark ∧ FrData k₀ fr ∧ Module.finrank ℝ Z.read.toLinearMap.ker=n+1-n/20 ∧
      patches q ∧ ∀ k,∃ (sIso : costalk SmG q k ≃+ (integral k).obj (normalPair Z.read.toLinearMap.ker))
        (lIso : costalk LgG (smallToBig q) k ≃+ (integral k).obj (normalPair Z.read.toLinearMap.ker)),
        ∀ v,lIso ((nativeGerm q).push k v) = sIso v := by
  classical
  let a : SphereFam := q.val
  let Tg := EnergyTangentProduct a.val
  let Par := Tg × Pol
  have rank : allFourRankThree a.val := (not_exceptional_energy (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R a 0 q.property).1
  have miss : ∃ ang : Angles,¬ Surjective (Compression a.val 0 ang) := by
    by_contra! onto
    exact bad ⟨rank,onto⟩
  let basis : Module.Basis (Fin (n-1)) ℝ (Nrm x) := Module.finBasisOfFinrankEq ℝ (Nrm x)
    (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
  obtain ⟨mark,hit⟩ := (fullEnergy_failure_iff (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c basis a.val 0).mpr miss
  obtain ⟨basis₁,idx,k₀,fr,Z,O,B,A,atChart,data,op,ctr,_,_,dim,record,equations,_,_,_⟩ :=
    full_energy_discriminant_slice_with_frame (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a metric
      hn inj κ frames hR hf hsol 0 q.property mark hit
  let F := Z.residual
  let «G» : Set Tg := {t | F (t,0)≠0}
  let H : Set Par := {p | F p≠0}
  have ga : ∀ t∈A.chart.source,t∈«G» ↔ (A.chart t).2≠0 := fun t _ => by
    change F (t,0) ≠ 0 ↔ (A.chart t).2 ≠ 0
    rw [A.normal_coordinate t]
  have hb : ∀ p∈B.chart.source,p∈H ↔ (B.chart p).2≠0 := fun p _ => by
    change F p ≠ 0 ↔ (B.chart p).2 ≠ 0
    rw [B.normal_coordinate p]
  let h : Germ «G» H 0 (0,0) :=
    ⟨fun t => (t,0),univ,univ_mem,(continuous_id.prodMk continuous_const).continuousOn,rfl,fun _ _ hg => hg⟩
  let j : Germ SmallG LargeG a (a,0) :=
    ⟨fun t => (t,0),univ,univ_mem,(continuous_id.prodMk continuous_const).continuousOn,rfl,fun _ _ hg => hg⟩
  let e := energyProductHemisphere R hR a
  let e' := e.prod (OpenPartialHomeomorph.refl Pol)
  have e0 : e 0=a := energyChart_center R hR a
  have ep0 : e' (0,0)=(a,0) := Prod.ext e0 rfl
  have in0 : (0:Tg)∈e.source := mem_univ _
  have inP : ((0,0):Par)∈e'.source := ⟨in0,mem_univ _⟩
  have rank0 : allFourRankThree (energyHemisphereFamily R a.val 0) := by
    rw [energyHemisphere_zero R hR a.val]
    exact rank
  have chartContinuous : Continuous (fun p : Par => energyHemisphereFamily R a.val p.1) :=
    (energyHemisphere_smooth R hR a.val).continuous.comp continuous_fst
  have nearRank : ∀ᶠ p : Par in 𝓝 (0,0),allFourRankThree (energyHemisphereFamily R a.val p.1) :=
    chartContinuous.continuousAt.tendsto ((isOpen_allFourRankThree n).mem_nhds rank0)
  have bigNear : ∀ᶠ p : Par in 𝓝 (0,0),p∈H ↔ e' p∈LargeG := by
    filter_upwards [op.mem_nhds ctr,nearRank] with p inside r3
    have eq := (equations p inside).1
    change F p≠0 ↔ allFourRankThree (energyHemisphereFamily R a.val p.1) ∧
      ∀ ang,Surjective (Compression (energyHemisphereFamily R a.val p.1) p.2 ang)
    constructor
    · exact fun nonzero => ⟨r3,fun ang => by
        by_contra stop
        exact nonzero (eq.mp ⟨ang,stop⟩)⟩
    · rintro ⟨_,onto⟩ zero
      obtain ⟨ang,stop⟩ := eq.mpr zero
      exact stop (onto ang)
  have atZero : ContinuousAt (fun t : Tg => (t,(0:Pol))) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have smallNear : ∀ᶠ t : Tg in 𝓝 0,t∈«G» ↔ e t∈SmallG := atZero.tendsto bigNear
  obtain ⟨l,_,lf,_,lb,_⟩ := chart_germs e in0 e0 smallNear
  obtain ⟨r,_,rf,_,rb,_⟩ := chart_germs e' inP ep0 bigNear
  have coordSquare : r.f ∘ h.f =ᶠ[𝓝 (0:Tg)] j.f ∘ l.f := by
    rw [lf,rf]
    exact Eventually.of_forall fun _ => rfl
  have eqRes : F ∘ h.f =ᶠ[𝓝 (0:Tg)] (fun t => F (t,0)) := Eventually.of_forall fun _ => rfl
  let u := retainedInclusion RetainedSmall SmallG q
  let v := retainedInclusion RetainedLarge LargeG (smallToBig q)
  have square : v.f ∘ (nativeGerm q).f =ᶠ[𝓝 q] j.f ∘ u.f := Eventually.of_forall fun _ => rfl
  obtain ⟨sc,_,_⟩ := energy_exceptional_closed_on_small_and_marked (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε
    x s c b R metric hn inj κ frames hR hf hsol
  have lc := isClosed_energyExceptional (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R metric
    hn inj κ frames hR hf hsol
  have smallOpen : RetainedSmall ∈ 𝓝 q.val := sc.isOpen_compl.mem_nhds q.property
  have largeOpen : RetainedLarge ∈ 𝓝 (smallToBig q).val := lc.isOpen_compl.mem_nhds (smallToBig q).property
  have opPatches : patches q := by
    intro N T
    exact NormalSlicePatches.cofinal_realized_slice (G := SmallG) (H := LargeG)
      (A := «G») (B := H) (W := RetainedSmall) (V := RetainedLarge) A B ga hb h eqRes e e' q (smallToBig q) (smallToBig).hom
      (show MapsTo smallToBig SmG LgG from fun _ hg => hg) in0 inP e0 ep0
      smallOpen largeOpen
      (Eventually.of_forall fun _ _ => rfl) smallNear bigNear N T
  refine ⟨mark,basis₁,idx,k₀,fr,Z,hit,atChart,?_,data,dim,opPatches,?_⟩
  · simpa only [Z.mark_at] using record
  intro k
  let ul := AddEquiv.ofBijective (u.push k) (retained_bijective RetainedSmall SmallG q smallOpen k)
  let vr := AddEquiv.ofBijective (v.push k) (retained_bijective RetainedLarge LargeG (smallToBig q) largeOpen k)
  let el := AddEquiv.ofBijective (l.push k) (lb k)
  let er := AddEquiv.ofBijective (r.push k) (rb k)
  exact transportSliceReadings ul vr el er ((nativeGerm q).push k) (h.push k) (j.push k)
    (costalkIso A «G» ga k) (costalkIso B H hb k)
    (germ_square (nativeGerm q) j u v square k)
    (germ_square h j l r coordSquare k)
    (push_read A B ga hb h eqRes k)

theorem retained_energy_slice_read_with_frame
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (q : ↥RetainedSmall) (bad : q∉SmG) :
    ∃ (mark : Marks) (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (idx : ProjectorChartIndex n (n-1) (Nrm x))
      (k₀ : Mod) (fr : Fr) (Z : RegularProjectionGerm
        (spherePolynomialEquation (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (f := f) «D» raw z sf ds x s c b R q.val basis idx.pivot fr) (0,(0:Pol)) k₀),
      AtMark q.val.val 0 mark ∧ k₀∈(originalProjectorChart (SparseIntegerCharacters.oldRows z) basis idx).source ∧
      chartMark (SparseIntegerCharacters.oldRows z) basis idx.pivot k₀=mark ∧ FrData k₀ fr ∧ Module.finrank ℝ Z.read.toLinearMap.ker=n+1-n/20 ∧
      ∀ k,∃ (sIso : costalk SmG q k ≃+ (integral k).obj (normalPair Z.read.toLinearMap.ker))
        (lIso : costalk LgG (smallToBig q) k ≃+ (integral k).obj (normalPair Z.read.toLinearMap.ker)),
        ∀ v,lIso ((nativeGerm q).push k v) = sIso v := by
  obtain ⟨mark,basis,idx,k₀,fr,Z,hit,src,record,frameData,dim,_,read⟩ :=
    retained_energy_slice_read_with_frame_and_open (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol q bad
  exact ⟨mark,basis,idx,k₀,fr,Z,hit,src,record,frameData,dim,read⟩

theorem retained_energy_slice_open_patches
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (q : ↥RetainedSmall) (bad : q∉SmG) :
    patches q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,P,_⟩ :=
    retained_energy_slice_read_with_frame_and_open (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol q bad
  exact P

theorem retained_energy_slice_read
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (q : ↥RetainedSmall) (bad : q∉SmG) :
    ∃ L : (Fin (2*n-1) → ℝ) →L[ℝ] ProjectorModel n (n-1),
      Module.finrank ℝ L.toLinearMap.ker=n+1-n/20 ∧ ∀ k,
      ∃ (sIso : costalk SmG q k ≃+ (integral k).obj (normalPair L.toLinearMap.ker))
        (lIso : costalk LgG (smallToBig q) k ≃+ (integral k).obj (normalPair L.toLinearMap.ker)),
        ∀ v,lIso ((nativeGerm q).push k v) = sIso v := by
  obtain ⟨_,_,_,_,_,Z,_,_,_,_,dim,read⟩ :=
    retained_energy_slice_read_with_frame (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol q bad
  exact ⟨Z.read,dim,read⟩

/-- The local maps required by the original Thom comparison are the ones
induced by the zero-polynomial inclusion on the retained spaces. -/
theorem retained_energy_slice_bijective
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (q : ↥RetainedSmall) (bad : q∉SmG) (k : ℕ) : Bijective ((nativeGerm q).push k) := by
  obtain ⟨_,_,read⟩ := retained_energy_slice_read (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
    metric hn inj κ frames hR hf hsol q bad
  obtain ⟨u,v,law⟩ := read k
  exact ⟨fun h h' eq => u.injective ((law h).symm.trans ((congrArg v eq).trans (law h'))),fun w =>
    ⟨u.symm (v w),v.injective ((law _).trans (u.apply_symm_apply _))⟩⟩

#print axioms energySliceGerm
#print axioms energySliceGerm_original
#print axioms retainedSliceFrameData
#print axioms retainedOpenSlicePatches
#print axioms retained_energy_slice_read_with_frame_and_open
#print axioms retained_energy_slice_read_with_frame
#print axioms retained_energy_slice_open_patches
#print axioms retained_energy_slice_read
#print axioms retained_energy_slice_bijective

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

