import CriticalEmbedding.Coefficients.OriginalIncidenceAvoidance
import CriticalEmbedding.Coefficients.SingularFaceHomotopies

/-! The four original deletion problems in the singular chain comparison.
The same material, height, coefficient tuple and closed exceptional set
are used on both the parameter and nonpolar marked sides. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ClosedIncidence
open ColorCarrier.SingularCone SingularSubdivision
open scoped ContDiff Topology BigOperators Classical InnerProductSpace

private theorem simplexRemoval_of_compact_coordinates {Y : Type*} [TopologicalSpace Y] {b : ℕ} {S : Set Y}
    (test : ∀ d<b,let K := range (coordinates (d := d))
      ∀ B : Set K,IsClosed B → ∀ F : C(K,Y),(∀ x∈B,F x∉S) →
        ∃ G : C(K,Y),Nonempty (F.HomotopyRel G B) ∧ ∀ x,G x∉S) : SimplexRemoval S b := by
  intro d dim f clean
  let e := simplexCoordinateHomeomorph d
  let B : Set (range (coordinates (d := d))) := e '' boundarySet d
  have clB : IsClosed B := e.isClosedMap _ (boundarySet_closed d)
  let F : C(range (coordinates (d := d)),Y) := f.comp (_root_.toContinuousMap e.symm)
  have fix (x) (hx : x∈B) : F x∉S := by
    obtain ⟨v,hv,rfl⟩ := hx
    change f (e.symm (e v))∉S
    rw [e.symm_apply_apply]
    exact clean v hv
  obtain ⟨G,⟨H⟩,avoid⟩ := test d dim B clB F fix
  let pull : C(unitInterval×Dom (d+1),Y) := ⟨fun p => H (p.1,e p.2),H.continuous.comp
    (continuous_fst.prodMk (e.continuous.comp continuous_snd))⟩
  refine ⟨G.comp (_root_.toContinuousMap e), ⟨{
    toContinuousMap := pull
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }⟩, fun x => avoid (e x)⟩
  · intro x
    exact (H.apply_zero (e x)).trans (congrArg f (e.symm_apply_apply x))
  · intro x
    exact H.apply_one (e x)
  · intro t x hx
    exact (H.eq_fst t (mem_image_of_mem e hx)).trans (congrArg f (e.symm_apply_apply x))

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
  {J : Type*} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => (fun α : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,α,s))))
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
local notation "SmallInc" => {y : EnergyInc // Prod.snd (Prod.snd (Subtype.val y))=0}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable (pol : P →L[ℝ] (J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ]
  normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))
local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)
local notation "Pzero" => (Fin 0 → ℝ)
local notation "Zer" => (0 : Pzero →L[ℝ] Pol)
local notation "Bad" => exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "BadPol" => exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R IdP
local notation "BadZero" => exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pzero) «D» raw z m ρ sf θ d ds δ C ε x s c R Zer

/-- The full exceptional image in the parameter space has codimension
at least n+6 in every physical energy chart, also on the zero slice. -/
theorem original_parameter_deletion_chart_cover
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols) :
    locallyCoveredBad (SphereFam×P) {p | (p.1.val,p.2)∈Bad pol} (n+6) := by
  intro p
  let basis := Module.finBasisOfFinrankEq ℝ (Nrm x)
    (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
  let i : Fin (n-1) := ⟨0,by omega⟩
  let idx : ProjectorChartIndex n (n-1) (Nrm x) := ⟨i,basis i,0⟩
  let a : SphereFam := p.1
  let A := energyProductHemisphere R hR a
  let chart := A.symm.prod (OpenPartialHomeomorph.refl P)
  have center : A (0 : EnergyTangentProduct a.val) = a := energyChart_center R hR a
  have ha : a∈A.target := (congrArg (fun q : SphereFam => q∈A.target) center).mp
    (A.map_source (mem_univ (0 : EnergyTangentProduct a.val)))
  obtain ⟨covered,_⟩ := exceptional_in_real_coordinates (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R a basis pol idx metric hn hR κ frames hf hsol
  apply local_cover_in_coordinates p chart ⟨ha,mem_univ _⟩
  exact covered.mono (fun _ h => h.2) (fun v _ => ⟨mem_univ _,mem_univ _⟩) (fun _ h => h)

private theorem locallyCoveredBad_congr_top {Y : Type*} {t₁ t₂ : TopologicalSpace Y} (h : t₁ = t₂)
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

/-- The exact four relative removal statements required for straightening
singular chains. On the marked spaces the allowance is n+6-c, while on
the ordinary parameter spaces it is n+6. For each simplex every point
of a prescribed clean boundary remains fixed at every time. -/
theorem original_four_simplex_removals
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols) :
    let cod := n+1-n/20
    let smallH : Set SphereFam := {a | (a.val,(0:Pol))∈BadPol}
    let largeH : Set (SphereFam×Pol) := {p | (p.1.val,p.2)∈BadPol}
    let smallJ : Set SmallInc := {p | (p.val.val.2.1,p.val.val.2.2)∈BadPol}
    let largeJ : Set EnergyInc := {p | (p.val.2.1,p.val.2.2)∈BadPol}
    SimplexRemoval smallH (n+6) ∧ SimplexRemoval largeH (n+6) ∧
      SimplexRemoval smallJ (n+6-cod) ∧ SimplexRemoval largeJ (n+6-cod) := by
  intro cod smallH largeH smallJ largeJ
  have cLarge : IsClosed largeH := isClosed_energyExceptional (f := f) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj κ frames hR hf hsol
  have cSmall : IsClosed smallH := (energy_exceptional_closed_on_small_and_marked (f := f) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj κ frames hR hf hsol).1
  have covLargeN := original_parameter_deletion_chart_cover (P := Pol) (f := f) (code := code) «D» raw z m ρ sf θ d ds
    δ C ε x s c b R IdP metric hn inj κ frames hR hf hsol
  have covLarge := locallyCoveredBad_congr_top
    (congrArg (fun t => @instTopologicalSpaceProd SphereFam Pol _ t)
      (pi_top_eq_normed_top (ι := J) (F := fun _ => Old x →L[ℝ] Nrm x)).symm) covLargeN
  have hLarge : SimplexRemoval largeH (n+6) := simplexRemoval_of_chart_cover cLarge covLarge
  let expanded : Set (SphereFam×Pzero) := {p | (p.1.val,p.2)∈BadZero}
  have zeroSlice (v : SphereFam×Pzero) : v∈expanded ↔ v.1∈smallH := by
    rcases v with ⟨A,u⟩
    have hu : u=0 := by
      funext i
      exact Fin.elim0 i
    subst u
    rfl
  have cZ : IsClosed expanded := by
    rw [show expanded = (Prod.fst : SphereFam×Pzero → SphereFam) ⁻¹' smallH from Set.ext zeroSlice]
    exact cSmall.preimage continuous_fst
  have covZN := original_parameter_deletion_chart_cover (P := Pzero) (f := f) (code := code) «D» raw z m ρ sf θ d ds
    δ C ε x s c b R Zer metric hn inj κ frames hR hf hsol
  have covZ := locallyCoveredBad_congr_top
    (congrArg (fun t => @instTopologicalSpaceProd SphereFam Pzero _ t)
      (pi_top_eq_normed_top (ι := Fin 0) (F := fun _ => ℝ)).symm) covZN
  have hZ : SimplexRemoval expanded (n+6) := simplexRemoval_of_chart_cover cZ covZ
  have hSmall : SimplexRemoval smallH (n+6) := by
    intro k hk F clean
    let G : C(Dom (k+1),SphereFam×Pzero) := ⟨fun x => (F x,0),F.continuous.prodMk continuous_const⟩
    have cleanG (v) (hv : v∈boundarySet k) : G v∉expanded :=
      fun h => clean v hv ((zeroSlice (G v)).mp h)
    obtain ⟨q,⟨H⟩,avoid⟩ := hZ k hk G cleanG
    let drop : C(Dom (k+1),SphereFam) := ⟨fun x => (q x).1,continuous_fst.comp q.continuous⟩
    let trace : C(unitInterval×Dom (k+1),SphereFam) := ⟨fun x => (H x).1,continuous_fst.comp H.continuous⟩
    refine ⟨drop, ⟨{
      toContinuousMap := trace
      map_zero_left := fun x => congrArg Prod.fst (H.apply_zero x)
      map_one_left := fun x => congrArg Prod.fst (H.apply_one x)
      prop' := fun t x hx => congrArg Prod.fst (H.eq_fst t hx)
    }⟩, fun v h => avoid v ((zeroSlice (q v)).mpr h)⟩
  have marked (j : ℕ) (dim : j<n+6-cod) :=
    original_nonpolar_relative_avoidance (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj κ
      frames hR hf hsol (range (coordinates (d := j))) (isCompact_range coordinates_embedding.continuous)
      (bundledSimplexCoordinatesCover j (n+6-cod) dim)
  refine ⟨hSmall,hLarge,simplexRemoval_of_compact_coordinates (S := smallJ) (b := n+6-cod) ?_,
    simplexRemoval_of_compact_coordinates (S := largeJ) (b := n+6-cod) ?_⟩
  · exact fun j hj B hB => (marked j hj B hB).1
  · exact fun j hj B hB => (marked j hj B hB).2

#print axioms original_parameter_deletion_chart_cover
#print axioms original_four_simplex_removals

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

