import CriticalEmbedding.Coefficients.FullEnergyRegularLocus
import CriticalEmbedding.Coefficients.NativeGoodPairSequence
import CriticalEmbedding.Coefficients.RealizedSlicePatches

/-! Local integral homology of the actual small-to-large inclusion on the
retained energy parameters. The same residual of the full Fourier system
is read in both the tangent product and its zero-polynomial slice. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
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

private theorem withFrameGerms {B I K E O : Type*}
    {Z : B → I → K → E → Type*}
    {U V : ∀ b i k e, Z b i k e → O → Type*}
    {H : ∀ b i k e z o, U b i k e z o → V b i k e z o → Prop} {T : Prop}
    (src : ∃ b i k e z o u v, H b i k e z o u v)
    (use : ∀ b i k e z o u v, H b i k e z o u v → T) : T := by
  obtain ⟨b,i,k,e,z,o,u,v,h⟩ := src
  exact use b i k e z o u v h

private theorem withSliceEvidence {A B I K E : Type*} {Z : B → I → K → E → Type*}
    {H : ∀ (a : A) (b : B) (i : I) (k : K) (e : E), Z b i k e → Prop} {T : Prop}
    (src : ∃ a b i k e z, H a b i k e z)
    (use : ∀ a b i k e z, H a b i k e z → T) : T := by
  obtain ⟨a,b,i,k,e,z,h⟩ := src
  exact use a b i k e z h

private theorem slice_pi_top_eq_normed_top {ι : Type*} [Fintype ι] {F : ι → Type*}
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

private theorem productSliceCore {P T Y X : Type} [TopologicalSpace X]
    [pN : NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [tN : NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (F : P × T → Y) (O : Set (P × T))
    (B : ResidualCoordinates F (0,0) O)
    (A : ResidualCoordinates (fun t : P => F (t,0)) 0 ((fun t : P => (t,(0:T))) ⁻¹' O))
    [pTop : TopologicalSpace P] [tTop : TopologicalSpace T]
    (hpTop : pTop = pN.toUniformSpace.toTopologicalSpace)
    (htTop : tTop = tN.toUniformSpace.toTopologicalSpace)
    (W G : Set X) (V H : Set (X × T)) (w : W) (f : C(W,V))
    (pres : MapsTo f (Subtype.val ⁻¹' G) (Subtype.val ⁻¹' H))
    (g : Germ (Subtype.val ⁻¹' G) (Subtype.val ⁻¹' H) w (f w))
    (fg : g.f = (f : W → V)) (fp : ∀ u : W,(f u).val=(u.val,0))
    (slice : ∀ x : X,x∈G ↔ (x,(0:T))∈H)
    (e : OpenPartialHomeomorph P X) (e0 : e 0=w.val) (in0 : (0:P)∈e.source)
    (smallOpen : W ∈ 𝓝 w.val) (largeOpen : V ∈ 𝓝 (f w).val)
    (bigNear : ∀ᶠ p : P × T in 𝓝 (0,0),F p≠0 ↔ (e p.1,p.2)∈H) :
    (∀ (N : Neighborhood w) (D : Neighborhood (f w)),
      ∃ (U : Set W) (S : Set V),IsOpen U ∧ w∈U ∧ U⊆N.val ∧
        IsOpen S ∧ f w∈S ∧ S⊆D.val ∧ ∃ cut : MapsTo f U S,
        ∀ k,IsIso ((integral k).map (NormalSlicePatches.onPatch f pres cut))) ∧
    ∀ k, ∃ (sIso : costalk (Subtype.val ⁻¹' G) w k ≃+ (integral k).obj (normalPair Y))
      (lIso : costalk (Subtype.val ⁻¹' H) (f w) k ≃+ (integral k).obj (normalPair Y)),
      ∀ v,lIso (g.push k v) = sIso v := by
  subst pTop
  subst tTop
  classical
  let S : Set P := {t | F (t,0)≠0}
  let D : Set (P × T) := {p | F p≠0}
  have ga : ∀ t∈A.chart.source,t∈S ↔ (A.chart t).2≠0 := fun t _ => by
    change F (t,0) ≠ 0 ↔ (A.chart t).2 ≠ 0
    rw [A.normal_coordinate t]
  have hb : ∀ p∈B.chart.source,p∈D ↔ (B.chart p).2≠0 := fun p _ => by
    change F p ≠ 0 ↔ (B.chart p).2 ≠ 0
    rw [B.normal_coordinate p]
  let h : Germ S D 0 (0,0) :=
    ⟨fun t => (t,0),univ,univ_mem,(continuous_id.prodMk continuous_const).continuousOn,rfl,fun _ _ hg => hg⟩
  let j : Germ G H w.val (f w).val :=
    ⟨fun t => (t,0),univ,univ_mem,(continuous_id.prodMk continuous_const).continuousOn,
      (fp w).symm,fun t _ hg => (slice t).mp hg⟩
  let e' := e.prod (OpenPartialHomeomorph.refl T)
  have ep0 : e' (0,0)=(f w).val := by rw [fp w]; exact Prod.ext e0 rfl
  have inP : ((0,0):P × T)∈e'.source := ⟨in0,mem_univ _⟩
  have large : ∀ᶠ p : P × T in 𝓝 (0,0),p∈D ↔ e' p∈H := bigNear
  have atZero : ContinuousAt (fun t : P => (t,(0:T))) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have small : ∀ᶠ t : P in 𝓝 0,t∈S ↔ e t∈G := by
    filter_upwards [atZero.tendsto large] with t ht
    exact ht.trans (slice (e t)).symm
  have eqRes : F ∘ h.f =ᶠ[𝓝 (0:P)] (fun t => F (t,0)) := Eventually.of_forall fun _ => rfl
  refine ⟨NormalSlicePatches.cofinal_realized_slice (G := G) (H := H)
    (A := S) (B := D) (W := W) (V := V) A B ga hb h eqRes e e' w (f w) f pres
    in0 inP e0 ep0 smallOpen largeOpen (Eventually.of_forall fun t m => fp ⟨e t,m⟩) small large,?_⟩
  obtain ⟨l,_,lf,_,lb,_⟩ := chart_germs e in0 e0 small
  obtain ⟨r,_,rf,_,rb,_⟩ := chart_germs e' inP ep0 large
  have coordSquare : r.f ∘ h.f =ᶠ[𝓝 (0:P)] j.f ∘ l.f := by
    rw [lf,rf]
    exact Eventually.of_forall fun _ => rfl
  let u := retainedInclusion W G w
  let v := retainedInclusion V H (f w)
  have square : v.f ∘ g.f =ᶠ[𝓝 w] j.f ∘ u.f := by
    rw [fg]
    exact Eventually.of_forall fun t => fp t
  intro k
  let ul := AddEquiv.ofBijective (u.push k) (retained_bijective W G w smallOpen k)
  let vr := AddEquiv.ofBijective (v.push k) (retained_bijective V H (f w) largeOpen k)
  let el := AddEquiv.ofBijective (l.push k) (lb k)
  let er := AddEquiv.ofBijective (r.push k) (rb k)
  exact transportSliceReadings ul vr el er (g.push k) (h.push k) (j.push k)
    (costalkIso A S ga k) (costalkIso B D hb k)
    (germ_square g j u v square k) (germ_square h j l r coordSquare k) (push_read A B ga hb h eqRes k)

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
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R

local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)

local notation "SmallBad" => ({a : SphereFam | (Subtype.val a,(0:Pol))∈Bad IdP})
local notation "LargeBad" => ({p : SphereFam×Pol | (Subtype.val (Prod.fst p),Prod.snd p)∈Bad IdP})
local notation "RetainedSmall" => ((SmallBad)ᶜ : Set SphereFam)
local notation "RetainedLarge" => ((LargeBad)ᶜ : Set (SphereFam × Pol))

local notation "SmallG" => prescribedSmallGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "LargeG" => prescribedEnergyGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R IdP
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

private abbrev retainedTangentNS {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v) := inferInstance

private abbrev retainedProductNS {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v × W) := inferInstance

attribute [local instance 2200] retainedTangentNS retainedProductNS

-- Infer the tangent product instances on the sphere before introducing
-- the proof that the point lies in the retained complement.
private abbrev retainedProjectionGerm (a : SphereFam)
    (F : ((EnergyTangentProduct a.val × Pol) × Mod) → (Fin (2*n-1) → ℝ)) (k : Mod) :=
  RegularProjectionGerm F ((0,0) : EnergyTangentProduct a.val × Pol) k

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
      (k₀ : Mod) (fr : Fr) (Z : retainedProjectionGerm (f := f) (x := x) (R := R) (J := J) q.val
        (spherePolynomialEquation (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (f := f) «D» raw z sf ds x s c b R q.val basis idx.pivot fr) k₀),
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
    exact not_forall.mp (fun onto => bad ⟨rank,onto⟩)
  let basis : Module.Basis (Fin (n-1)) ℝ (Nrm x) := Module.finBasisOfFinrankEq ℝ (Nrm x)
    (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
  obtain ⟨mark,hit⟩ := (fullEnergy_failure_iff (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c basis a.val 0).mpr miss
  refine withFrameGerms
    (full_energy_discriminant_slice_with_frame (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a metric
      hn inj κ frames hR hf hsol 0 q.property mark hit) ?_
  intro basis₁ idx k₀ fr Z O B A cert
  have atChart := cert.1
  have data := cert.2.1
  have op := cert.2.2.1
  have ctr := cert.2.2.2.1
  have tail := cert.2.2.2.2.2.2
  have dim := tail.1
  have record := tail.2.1
  have equations := tail.2.2.1
  let F := Z.residual
  let e := energyProductHemisphere R hR a
  have rank0 : allFourRankThree (energyHemisphereFamily R a.val 0) := by
    rw [energyHemisphere_zero R hR a.val]
    exact rank
  have chartContinuous : Continuous (fun p : Par => energyHemisphereFamily R a.val p.1) :=
    (energyHemisphere_smooth R hR a.val).continuous.comp continuous_fst
  have nearRank : ∀ᶠ p : Par in 𝓝 (0,0),allFourRankThree (energyHemisphereFamily R a.val p.1) :=
    ((isOpen_allFourRankThree n).preimage chartContinuous).mem_nhds (x := ((0,0) : Par)) rank0
  have bigNear : ∀ᶠ p : Par in 𝓝 (0,0),F p≠0 ↔ (e p.1,p.2)∈LargeG := by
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
  have closureInfo := energy_exceptional_closed_on_small_and_marked (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε
    x s c b R metric hn inj κ frames hR hf hsol
  have lc := isClosed_energyExceptional (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R metric
    hn inj κ frames hR hf hsol
  have smallOpen : RetainedSmall ∈ 𝓝 q.val := closureInfo.1.isOpen_compl.mem_nhds q.property
  have largeOpen : RetainedLarge ∈ 𝓝 (smallToBig q).val := lc.isOpen_compl.mem_nhds (smallToBig q).property
  refine ⟨mark,basis₁,idx,k₀,fr,Z,hit,atChart,?_,data,dim,?_⟩
  · exact (congrArg (chartMark (SparseIntegerCharacters.oldRows z) basis₁ idx.pivot) Z.mark_at).symm.trans record
  exact productSliceCore (P := Tg) (T := Pol) (X := SphereFam) (Y := ↥(Z.read.toLinearMap.ker))
    F O B A
    (slice_pi_top_eq_normed_top (ι := OldLine n) (F := fun i => ↥((innerSL ℝ (a.val i)).toLinearMap.ker)))
    (slice_pi_top_eq_normed_top (ι := J) (F := fun _ => Old x →L[ℝ] Nrm x))
    RetainedSmall SmallG RetainedLarge LargeG q (smallToBig).hom
    (fun _ hg => hg) (nativeGerm q) rfl (fun _ => rfl) (fun _ => Iff.rfl)
    e (energyChart_center R hR a) (mem_univ _) smallOpen largeOpen bigNear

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
      (k₀ : Mod) (fr : Fr) (Z : retainedProjectionGerm (f := f) (x := x) (R := R) (J := J) q.val
        (spherePolynomialEquation (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (f := f) «D» raw z sf ds x s c b R q.val basis idx.pivot fr) k₀),
      AtMark q.val.val 0 mark ∧ k₀∈(originalProjectorChart (SparseIntegerCharacters.oldRows z) basis idx).source ∧
      chartMark (SparseIntegerCharacters.oldRows z) basis idx.pivot k₀=mark ∧ FrData k₀ fr ∧ Module.finrank ℝ Z.read.toLinearMap.ker=n+1-n/20 ∧
      ∀ k,∃ (sIso : costalk SmG q k ≃+ (integral k).obj (normalPair Z.read.toLinearMap.ker))
        (lIso : costalk LgG (smallToBig q) k ≃+ (integral k).obj (normalPair Z.read.toLinearMap.ker)),
        ∀ v,lIso ((nativeGerm q).push k v) = sIso v := by
  exact withSliceEvidence
    (retained_energy_slice_read_with_frame_and_open (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol q bad)
    (fun mark basis idx k₀ fr Z h =>
      ⟨mark,basis,idx,k₀,fr,Z,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2⟩)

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
  exact withSliceEvidence
    (retained_energy_slice_read_with_frame_and_open (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol q bad)
    (fun _ _ _ _ _ _ h => h.2.2.2.2.2.1)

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
  exact withSliceEvidence
    (retained_energy_slice_read_with_frame (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol q bad)
    (fun _ _ _ _ _ Z h => ⟨Z.read,h.2.2.2.2.1,h.2.2.2.2.2⟩)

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

