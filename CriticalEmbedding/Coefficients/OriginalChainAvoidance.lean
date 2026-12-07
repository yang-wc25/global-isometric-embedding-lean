import CriticalEmbedding.Coefficients.SingularFaceHomotopies

/-! The four original deletion problems in the singular chain comparison.
The same material, height, coefficient tuple and closed exceptional set
are used on both the parameter and nonpolar marked sides. -/

noncomputable section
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
  let B := e '' boundarySet d
  have clB : IsClosed B := e.isClosedMap _ (boundarySet_closed d)
  let F := f.comp e.symm.toContinuousMap
  have fix (x) (hx : x∈B) : F x∉S := by
    obtain ⟨v,hv,rfl⟩ := hx
    change f (e.symm (e v))∉S
    rw [e.symm_apply_apply]
    exact clean v hv
  obtain ⟨G,⟨H⟩,done⟩ := test d dim B clB F fix
  let pull : C(unitInterval×Dom (d+1),Y) := ⟨fun p => H (p.1,e p.2),H.continuous.comp
    (continuous_fst.prodMk (e.continuous.comp continuous_snd))⟩
  refine ⟨G.comp e.toContinuousMap,⟨{toContinuousMap := pull,map_zero_left := ?_,map_one_left := ?_,prop' := ?_}⟩,
    fun x => done (e x)⟩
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
local notation "Freq" => Frequency (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

variable (D : NativeInventory I₀ M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → Amb} (x : M) (s : Icc lo hi) {J : Type*} [Fintype J] (c : J → Freq →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "K" => (fun a : Angles => (Hold (x,a,s)).ker)
local notation "Rows" => (fun _ : Angles => originalMaskedOptional D raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → Old x →L[ℝ] Nrm x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ E₀)


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => (extChartAt I₀ x x,v,s.val : Host))
local notation "Row" => frameOptionalRow D raw z sf ds b x
local notation "Read" => originalNominatedRead D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot D raw z m ρ sf θ d ds δ C code ε x s c
local notation "Dir" => originalNominatedDirection D raw z m ρ sf θ d ds δ C code ε x s c

variable (R : OldLine n → ℝ)
local notation "SphereFam" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Marks" => ProjectiveMark (E := Nrm x) z.oldRows
local notation "RootAt" => fullEnergyMarkedRoot D raw z m ρ sf θ d ds δ C code ε x s c
local notation "EnergyInc" => NonpolarIncidence (E := Nrm x) z.oldRows K Rows c R
local notation "SmallInc" => {y : EnergyInc // y.val.2.2=0}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable (pol : P →L[ℝ] Pol)
local notation "Bad" => exceptionalOriginalSet D raw z m ρ sf θ d ds δ C code ε x s c R

local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)
local notation "Pzero" => (Fin 0 → ℝ)
local notation "Zer" => (0 : Pzero →L[ℝ] Pol)

/-- The full exceptional image in the parameter space has codimension
at least n+6 in every physical energy chart, also on the zero slice. -/
theorem original_parameter_deletion_chart_cover
    (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    locallyCoveredBad (SphereFam×P) {p | (p.1.val,p.2)∈Bad pol} (n+6) := by
  intro p
  let basis := Module.finBasisOfFinrankEq ℝ (Nrm x)
    (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
  let i : Fin (n-1) := ⟨0,by omega⟩
  let idx : ProjectorChartIndex n (n-1) (Nrm x) := ⟨i,basis i,0⟩
  let a := p.1
  let A := energyProductHemisphere R hR a
  let chart := A.symm.prod (OpenPartialHomeomorph.refl P)
  have ha : a∈A.target := (energyChart_center R hR a) ▸ A.map_source (mem_univ (0:EnergyTangentProduct a.val))
  obtain ⟨covered,_⟩ := exceptional_in_real_coordinates D raw z m ρ sf θ d ds δ C code ε x s c b R a basis
    pol idx metric hn hR κ frames hf hsol
  apply local_cover_in_coordinates p chart ⟨ha,mem_univ _⟩
  exact covered.mono (fun _ h => h.2) (fun v _ => ⟨mem_univ _,mem_univ _⟩) (fun _ h => h)

/-- The exact four relative removal statements required for straightening
singular chains. On the marked spaces the allowance is n+6-c, while on
the ordinary parameter spaces it is n+6. For each simplex every point
of a prescribed clean boundary remains fixed at every time. -/
theorem original_four_simplex_removals
    (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    let cod := n+1-n/20
    let smallH : Set SphereFam := {a | (a.val,(0:Pol))∈Bad IdP}
    let largeH : Set (SphereFam×Pol) := {p | (p.1.val,p.2)∈Bad IdP}
    let smallJ : Set SmallInc := {p | (p.val.val.2.1,p.val.val.2.2)∈Bad IdP}
    let largeJ : Set EnergyInc := {p | (p.val.2.1,p.val.2.2)∈Bad IdP}
    SimplexRemoval smallH (n+6) ∧ SimplexRemoval largeH (n+6) ∧
      SimplexRemoval smallJ (n+6-cod) ∧ SimplexRemoval largeJ (n+6-cod) := by
  intro cod smallH largeH smallJ largeJ
  have cLarge := isClosed_energyExceptional D raw z m ρ sf θ d ds δ C code ε x s c b R metric
    hn inj κ frames hR hf hsol
  have cSmall := (energy_exceptional_closed_on_small_and_marked D raw z m ρ sf θ d ds δ C code ε x s c b R
    metric hn inj κ frames hR hf hsol).1
  have hLarge := simplexRemoval_of_chart_cover cLarge (original_parameter_deletion_chart_cover D raw z m ρ sf θ d ds
    δ C code ε x s c b R IdP metric hn inj κ frames hR hf hsol)
  let expanded : Set (SphereFam×Pzero) := {p | (p.1.val,p.2)∈Bad Zer}
  have cZ : IsClosed expanded := cSmall.preimage (continuous_fst (Y := Pzero))
  have hZ := simplexRemoval_of_chart_cover cZ (original_parameter_deletion_chart_cover D raw z m ρ sf θ d ds
    δ C code ε x s c b R Zer metric hn inj κ frames hR hf hsol)
  have hSmall : SimplexRemoval smallH (n+6) := by
    intro k hk F clean
    let G : C(Dom (k+1),SphereFam×Pzero) := ⟨fun x => (F x,0),F.continuous.prodMk continuous_const⟩
    obtain ⟨q,⟨H⟩,done⟩ := hZ k hk G clean
    let drop : C(Dom (k+1),SphereFam) := ⟨fun x => (q x).1,continuous_fst.comp q.continuous⟩
    let trace : C(unitInterval×Dom (k+1),SphereFam) := ⟨fun x => (H x).1,continuous_fst.comp H.continuous⟩
    refine ⟨drop,⟨{toContinuousMap := trace,map_zero_left := fun x => congrArg Prod.fst (H.apply_zero x),
      map_one_left := fun x => congrArg Prod.fst (H.apply_one x),prop' := fun t x hx => congrArg Prod.fst (H.eq_fst t hx)}⟩,
      fun x => done x⟩
  have marked (j : ℕ) (dim : j<n+6-cod) :=
    original_nonpolar_relative_avoidance D raw z m ρ sf θ d ds δ C code ε x s c b R metric hn inj κ
      frames hR hf hsol (range (coordinates (d := j))) (isCompact_range coordinates_embedding.continuous)
      (bundledSimplexCoordinatesCover j (n+6-cod) dim)
  refine ⟨hSmall,hLarge,simplexRemoval_of_compact_coordinates ?_,simplexRemoval_of_compact_coordinates ?_⟩
  · exact fun j hj B hB => (marked j hj B hB).1
  · exact fun j hj B hB => (marked j hj B hB).2

#print axioms original_parameter_deletion_chart_cover
#print axioms original_four_simplex_removals

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
