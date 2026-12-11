import CriticalEmbedding.SignedPencils.P03.NativeRegisteredChartRows
import CriticalEmbedding.Coefficients.SlowCompressionPersistence

/-!
# Native compression seeds on the finite slow buffers

The fixed-slow coefficient election uses one array on the closure of each
of its open material-pulse buffers and for every torus angle there. Pulling
these buffers back to a previously chosen mark atlas preserves its actual
material coordinates, pulse, lifted angular rows and held kernel. The
selected coefficient on a given buffer is smooth in material position and
has the original fixed energy in every label.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances

open CriticalEmbedding.Stress SignedPencilScratch

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

open Function

section Pullback

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    {n : ℕ} {A : FiniteJetAtlas I M} {lo hi : ℝ}

local notation "Mark" => HeldChartMark E (n/20)
local notation "Slow" => (M × Icc lo hi)
local notation "Atlas" => NativeCompactMarkAtlas A n lo hi

/-- Retain the exact bounded pulse, including at the two endpoints,
when restricting a pre-existing lifted angular chart to a slow buffer. -/
def nativeSlabPoint (T : Atlas) (i : T.ids) (y : Mark) : Slow :=
  ((T.decode i y).1,(T.decode i y).2.2)

theorem nativeSlabPoint_continuousOn (T : Atlas) (i : T.ids) :
    ContinuousOn (nativeSlabPoint T i) (T.K i) :=
  (T.decode_continuousOn i).fst.prodMk (T.decode_continuousOn i).snd.snd

/-- The core of a slow buffer in a previously fixed material chart. -/
def nativeBufferedMarkCore (T : Atlas) (i : T.ids) (U : Set Slow) : Set Mark :=
  T.K i ∩ nativeSlabPoint T i ⁻¹' closure U

theorem nativeBufferedMarkCore_subset (T : Atlas) (i : T.ids) (U : Set Slow) :
    nativeBufferedMarkCore T i U⊆T.K i := inter_subset_left

theorem nativeBufferedMarkCore_compact (T : Atlas) (i : T.ids) (U : Set Slow) :
    IsCompact (nativeBufferedMarkCore T i U) := by
  let K := T.K i
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (T.compactK i)
  let σ (z : K) := nativeSlabPoint T i z.val
  have hσ : Continuous σ := (nativeSlabPoint_continuousOn T i).restrict
  let X := σ ⁻¹' closure U
  have hc : IsCompact X := (isClosed_closure.preimage hσ).isCompact
  have he : Subtype.val '' X=nativeBufferedMarkCore T i U := by
    ext z
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨k.property,hk⟩
    · intro hz
      exact ⟨⟨z,hz.1⟩,hz.2,rfl⟩
  rw [← he]
  exact hc.image continuous_subtype_val

/-- The interiors cover the original core in its relative topology.
Each closed refinement therefore preserves every already selected point. -/
theorem nativeBufferedMarkCore_cover {J : Type*} (T : Atlas) (i : T.ids)
    (U : J → Set Slow) (ho : ∀ j, IsOpen (U j)) (hcov : univ ⊆ ⋃ j,U j) :
    (∀ j, IsOpen ((fun y : T.K i => nativeSlabPoint T i y.val) ⁻¹' U j)) ∧
    (∀ y∈T.K i, ∃ j, nativeSlabPoint T i y∈U j) ∧
    (⋃ j,nativeBufferedMarkCore T i (U j))=T.K i := by
  have enroll (y : Mark) : ∃ j, nativeSlabPoint T i y∈U j :=
    mem_iUnion.mp (hcov (mem_univ (nativeSlabPoint T i y)))
  refine ⟨fun j => (ho j).preimage (nativeSlabPoint_continuousOn T i).restrict,
    fun y _ => enroll y,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact hj.1
  · intro hy
    obtain ⟨j,hj⟩ := enroll y
    exact mem_iUnion.mpr ⟨j,hy,subset_closure hj⟩

/-- Lifting the entire original marked slab through both finite covers
keeps the original decoded mark and all its lifted angles. -/
theorem nativeBufferedMarkCore_paid_cover {J : Type*} (T : Atlas)
    (U : J → Set Slow) (hcov : univ⊆⋃ j,U j) (p : PaidMark n M lo hi) :
    ∃ (i : T.ids) (j : J) (y : Mark), y∈nativeBufferedMarkCore T i (U j) ∧
      T.decode i y=p ∧ nativeSlabPoint T i y∈U j ∧
      nativeFiniteTorusAngles y=p.2.1 ∧ y.2.2=p.2.2.val := by
  obtain ⟨i,y,hy,hp⟩ := T.cover p
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcov (mem_univ (nativeSlabPoint T i y)))
  have hh := T.decode_values i y hy
  rw [hp] at hh
  exact ⟨i,j,y,⟨hy,subset_closure hj⟩,hp,hj,hh.2.1.symm,hh.2.2.symm⟩

end Pullback

section Original

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
    [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}

local notation "Marks" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" x:arg => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

private local instance (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

private local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

local notation "Atlas" => NativeCompactMarkAtlas «D».atlas n lo hi
local notation "Slab" => (M×Icc lo hi)
local notation "Paid" => PaidMark n M lo hi
local notation "Comp" => originalSlowCompression seed «D» raw z m ρ sf θ d ds lo hi ε δ C code
local notation "Held" => NativeStress.nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε
local notation:max "Rows" T:arg i:arg => nativeAtlasHeld «D» raw z b m ρ θ d ds δ C code lo hi ε T i
local notation "Sols" => terminalSolvedScalars «D» raw z m ρ θ ds ε

/-- Both names for the original held operator use the same measuring
solution, the last pulse slot, public harmonics and complete master code. -/
theorem native_original_held_for_slow_compression (p : Paid) :
    (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε p).toLinearMap=Held p := rfl

/-- The finite slow election's genuine original operator evaluated on
its original kernel, with the positive marked table in the pencil library. -/
theorem native_slow_compression_eq_original_residual (a : Par) (p : Paid) :
    Comp a p=(NativeStress.originalFourierResidual «D» raw z sf ds p.1
      (fun j => seed.parameterNormal p.1 (a j)) p.2.1).domRestrict (Held p).ker :=
  originalSlowCompression_primitive seed «D» raw z m ρ sf θ d ds lo hi ε δ C code a p

/-- At every decoded representative a slow compression epimorphism supplies
the registered seed surjectivity on the entire material kernel. -/
theorem native_buffered_registered_seed (hr : ∀ j, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j))
    (T : Atlas) (i : T.ids) (primal : Basis (Fin n) ℝ (Eu n))
    (a : Par) (y : Marks) (hy : y∈T.K i) (h : Surjective (Comp a (T.decode i y))) :
    let foot := fun w : Marks => (T.decode i w).1
    let c := T.center i
    let db := terminalCovectorBasis primal
    let β := fun w : Marks => nativeChartTerminalLabel «D» raw z b (c:M) db w.1
    let mask := fun w : Marks => nativeChartTerminalMask «D» (c:M) sf ds w.1
    Surjective (CriticalEmbedding.Stress.Phase1.compression (V := fun _ : M => PencilStressCoordinates n)
      foot (Rows T i) (fun v j => (mask v j • measuredSquareRow db (β v j)).toLinearMap)
      (fun x j => seed.parameterNormal x (a j)) (nativeFiniteMarkedAngle z)
      (fun _ => fourHarmonicAccelerationColumn) y) := by
  intro foot c db β mask
  apply native_original_compression_seed «D» raw z b m ρ θ d ds δ C code lo hi ε sf hr T i primal
    foot (fun x j => seed.parameterNormal x (a j)) y hy
  rwa [← native_slow_compression_eq_original_residual seed «D» raw z m ρ sf θ d ds lo hi ε δ C code]

/-- The local family of kernels can be used with every prior compact
atlas, without altering its original representatives or its measured table. -/
def nativeFiniteSlowBufferSeeds (t : Finset Slab) (U : t → Set Slab) (a : t → Par) : Prop :=
  ((univ : Set Slab)⊆⋃ j,U j) ∧ ∀ j, IsOpen (U j) ∧ IsCompact (closure (U j)) ∧
    ∀ x∈closure (U j), ∀ θ : Fin (n/20) → Real.Angle,
      Surjective (Comp (a j) (x.1,θ,x.2))

theorem nativeFiniteSlowBufferSeeds_original (t : Finset Slab) (U : t → Set Slab) (a : t → Par)
    (hb : nativeFiniteSlowBufferSeeds seed «D» raw z m ρ sf θ d ds lo hi ε δ C code t U a)
    (j : t) (p : Paid) (hp : (p.1,p.2.2)∈closure (U j)) :
    Surjective ((NativeStress.originalFourierResidual «D» raw z sf ds p.1
      (fun k => seed.parameterNormal p.1 (a j k)) p.2.1).domRestrict (Held p).ker) := by
  rw [← native_slow_compression_eq_original_residual seed «D» raw z m ρ sf θ d ds lo hi ε δ C code]
  exact (hb.2 j).2.2 (p.1,p.2.2) hp p.2.1

theorem nativeFiniteSlowBufferSeeds_chart (hr : ∀ j, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j))
    (t : Finset Slab) (U : t → Set Slab) (a : t → Par)
    (hb : nativeFiniteSlowBufferSeeds seed «D» raw z m ρ sf θ d ds lo hi ε δ C code t U a)
    (T : Atlas) (i : T.ids) (j : t) (y : Marks) (hy : y∈nativeBufferedMarkCore T i (U j))
    (primal : Basis (Fin n) ℝ (Eu n)) :
    let foot := fun w : Marks => (T.decode i w).1
    let db := terminalCovectorBasis primal
    let β := fun w : Marks => nativeChartTerminalLabel «D» raw z b (T.center i:M) db w.1
    let mask := fun w : Marks => nativeChartTerminalMask «D» (T.center i:M) sf ds w.1
    Surjective (CriticalEmbedding.Stress.Phase1.compression (V := fun _ : M => PencilStressCoordinates n)
      foot (Rows T i) (fun v k => (mask v k • measuredSquareRow db (β v k)).toLinearMap)
      (fun x k => seed.parameterNormal x (a j k)) (nativeFiniteMarkedAngle z)
      (fun _ => fourHarmonicAccelerationColumn) y) :=
  native_buffered_registered_seed seed «D» raw z m ρ sf θ d ds b lo hi ε δ C code hr T i primal (a j) y hy.1
    ((hb.2 j).2.2 (nativeSlabPoint T i y) hy.2 (T.decode i y).2.1)

private theorem contMDiff_slice_left {E H M P F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : P × M → F} (hg : ContMDiff ((𝓘(ℝ, P)).prod I) 𝓘(ℝ, F) ∞ g) (a : P) :
    ContMDiff I 𝓘(ℝ, F) ∞ (fun x => g (a, x)) :=
  hg.comp (contMDiff_const.prodMk contMDiff_id)

/-- The normal restriction of each elected column has the same coordinates
as its ambient representative. The energy normalization gives the sum
of the four original unweighted squared norms used by the sphere spray. -/
theorem native_slow_seed_fields
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (a : Par) (rank : ∀ j x, 3≤finrank ℝ (seed.deformed a j x).toLinearMap.range) :
    (∀ j, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,FourEnergy →L[ℝ] ReferenceAmbient n) ∞ (seed.deformed a j)) ∧
    (∀ x j u, seed.deformed a j x u∈Nrm x) ∧
    (∀ x j, (∑ k : Fin 4, ‖seed.deformed a j x (EuclideanSpace.single k 1)‖^2)=1) ∧
    (∀ x j, 3≤finrank ℝ (seed.parameterNormal x (a j)).range) ∧
    ∀ x j u, (seed.parameterNormal x (a j) u : ReferenceAmbient n)=seed.deformed a j x u := by
  refine ⟨fun j => contMDiff_slice_left (seed.deformed_smooth hf hi j) a,
    fun x j => seed.deformed_normal a j x,?_,fun x j => seed.moved_normal_rank a x j (rank j x),
    fun _ _ _ => rfl⟩
  intro x j
  have h := seed.deformed_energy a j x
  rw [acceleration_energy_identity] at h
  exact h

/-- Finite buffers for any positive-volume portion of a rank-preserving
raw ball. An existing open requirement can be built into that portion;
one parameter on each original closure works at every angle. -/
theorem native_slow_buffers_on_region
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (hn : 100≤n)
    (r κ : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ j x,3≤finrank ℝ (seed.deformed a j x).toLinearMap.range)
    (hr : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j))
    (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    {k : ℕ} (coords : (Fin k → ℝ) ≃L[ℝ] Par) (P : Set (Fin k → ℝ))
    (hP : 0<volume P) (hsub : ∀ p∈P, coords p∈Metric.closedBall (0 : Par) r) :
    ∃ (t : Finset Slab) (U : t → Set Slab) (v : t → Fin k → ℝ),
      (∀ j, v j∈P) ∧
      nativeFiniteSlowBufferSeeds seed «D» raw z m ρ sf θ d ds lo hi ε δ C code t U (fun j => coords (v j)) ∧
      ∀ j l x, 3≤finrank ℝ (seed.deformed (coords (v j)) l x).toLinearMap.range := by
  obtain ⟨t,U,v,hcov,hu⟩ := finite_slow_compression_buffers seed «D» raw z m ρ sf θ d ds b g lo hi ε δ C code
    hf hiRef hn r κ rank hr hs frames coords P hP hsub
  refine ⟨t,U,v,fun j => (hu j).2.2.1,⟨hcov,?_⟩,?_⟩
  · intro j
    exact ⟨(hu j).1,(hu j).2.1,(hu j).2.2.2⟩
  · intro j l x
    exact rank _ (hsub _ (hu j).2.2.1) l x

/-- Rank, smoothness, normalization, and the surjection on the original
held tensors, for an arbitrary open neighborhood of zero in the actual
normal coefficient array. There is no lower bound on its radius. -/
def nativeCompressionBufferAt (radius : ℝ) : Prop :=
  ∃ (t : Finset Slab) (U : t → Set Slab) (a : t → Par),
    nativeFiniteSlowBufferSeeds seed «D» raw z m ρ sf θ d ds lo hi ε δ C code t U a ∧
    (∀ j, ‖a j‖<radius) ∧
    ∀ j, (∀ k, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,FourEnergy →L[ℝ] ReferenceAmbient n) ∞ (seed.deformed (a j) k)) ∧
      (∀ x k u, seed.deformed (a j) k x u∈Nrm x) ∧
      (∀ x k, (∑ h : Fin 4, ‖seed.deformed (a j) k x (EuclideanSpace.single h 1)‖^2)=1) ∧
      (∀ x k, 3≤finrank ℝ (seed.parameterNormal x (a j k)).range) ∧
      ∀ x k u, (seed.parameterNormal x (a j k) u : ReferenceAmbient n)=seed.deformed (a j) k x u

theorem native_slow_buffers_from_rank_ball
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (hn : 100≤n)
    (r κ : ℝ) (hrank : 0<r)
    (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ j x,3≤finrank ℝ (seed.deformed a j x).toLinearMap.range)
    (hr : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j))
    (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    (radius : ℝ) (hρ : 0<radius) :
    nativeCompressionBufferAt seed «D» raw z m ρ sf θ d ds lo hi ε δ C code radius := by
  let coord := originalSprayRawDecode (OldLine n) (2*n-1)
  let v := min r radius
  let P := coord ⁻¹' Metric.ball (0 : Par) v
  have hv : 0<v := lt_min hrank hρ
  have hP : 0<volume P := (Metric.isOpen_ball.preimage coord.continuous).measure_pos volume
    ⟨0,by change coord 0∈Metric.ball (0 : Par) v; rw [map_zero]; exact Metric.mem_ball_self hv⟩
  have hnrm (p) (hp : p∈P) : ‖coord p‖<v := by
    have hp' : coord p ∈ Metric.ball (0 : Par) v := hp
    simpa only [Metric.mem_ball,dist_zero_right] using hp'
  have hsub (p) (hp : p∈P) : coord p∈Metric.closedBall (0 : Par) r := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hnrm p hp).le.trans (min_le_left _ _)
  obtain ⟨t,U,w,hw,hseed,hfull⟩ := native_slow_buffers_on_region seed «D» raw z m ρ sf θ d ds b g
    lo hi ε δ C code hf hiRef hn r κ rank hr hs frames coord P hP hsub
  exact ⟨t,U,fun j => coord (w j),hseed,fun j => (hnrm (w j) (hw j)).trans_le (min_le_right _ _),
    fun j => native_slow_seed_fields seed hf hiRef (coord (w j)) (hfull j)⟩

/-- The output on any previously fixed terminal atlas consists of compact
cores covering each of its original cores. The surjectivity uses the same
parameter as the smooth unit-energy normal coefficient on that core. -/
theorem nativeCompressionBufferAt_registered_atlas
    (hr : ∀ j, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j)) (radius : ℝ)
    (hbuf : nativeCompressionBufferAt seed «D» raw z m ρ sf θ d ds lo hi ε δ C code radius)
    (T : Atlas) (primal : T.ids → Basis (Fin n) ℝ (Eu n)) :
    ∃ (t : Finset Slab) (U : t → Set Slab) (a : t → Par),
      (∀ j, ‖a j‖<radius) ∧
      (∀ i, (⋃ j,nativeBufferedMarkCore T i (U j))=T.K i) ∧
      (∀ i j, IsCompact (nativeBufferedMarkCore T i (U j))) ∧
      (∀ j x k, 3≤finrank ℝ (seed.parameterNormal x (a j k)).range) ∧
      (∀ j x k, (∑ h : Fin 4, ‖seed.deformed (a j) k x (EuclideanSpace.single h 1)‖^2)=1) ∧
      ∀ (i : T.ids) (j : t) (y : Marks), y∈nativeBufferedMarkCore T i (U j) →
        let foot := fun v : Marks => (T.decode i v).1
        let db := terminalCovectorBasis (primal i)
        let β := fun w : Marks => nativeChartTerminalLabel «D» raw z b (T.center i:M) db w.1
        let mask := fun w : Marks => nativeChartTerminalMask «D» (T.center i:M) sf ds w.1
        Surjective (CriticalEmbedding.Stress.Phase1.compression (V := fun _ : M => PencilStressCoordinates n)
          foot (Rows T i) (fun v k => (mask v k • measuredSquareRow db (β v k)).toLinearMap)
          (fun x k => seed.parameterNormal x (a j k)) (nativeFiniteMarkedAngle z)
          (fun _ => fourHarmonicAccelerationColumn) y) := by
  obtain ⟨t,U,a,hseed,hsmall,hfields⟩ := hbuf
  refine ⟨t,U,a,hsmall,?_,fun i j => nativeBufferedMarkCore_compact T i (U j),
    fun j => (hfields j).2.2.2.1,fun j => (hfields j).2.2.1,?_⟩
  · intro i
    exact (nativeBufferedMarkCore_cover T i U (fun j => (hseed.2 j).1) hseed.1).2.2
  · intro i j y hy
    exact nativeFiniteSlowBufferSeeds_chart seed «D» raw z m ρ sf θ d ds b lo hi ε δ C code hr
      t U a hseed T i j y hy (primal i)

/-- Smoothness and rank costs are paid by the same native window and
reference immersion. Every sufficiently small positive coupling admits
real buffered epimorphisms in arbitrarily small coefficient balls. -/
theorem native_basic_window_finite_compression_seeds
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (hn : 100≤n)
    (hr : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j))
    (hsf : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (sf j))
    (hds : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (ds j))
    (hd : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (d j))
    (paid : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f, ∃ e > (0 : ℝ), ∀ ε∈Ioc 0 e, ∀ radius>0,
      nativeCompressionBufferAt seed «D» raw z m ρ sf θ d ds lo hi ε δ C code radius := by
  have dim : finrank ℝ (CriticalEmbedding.E n)=n := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  obtain ⟨seed⟩ := exists_unitReferenceSeed (by omega : 11≤n) dim f hf hiRef
  obtain ⟨r,hpos,rank⟩ := seed.rank_neighborhood hf hiRef
  have full := NativeBasicRankWindow.mainline «D» hn raw hr z m ρ sf θ d ds b g lo hi δ C code
    hsf hds hd paid
  obtain ⟨κ,_hκ,geometry⟩ := full
  obtain ⟨_,_,e,_,he,_,_,_,_,_,solve,works⟩ := geometry
  refine ⟨seed,e,he,?_⟩
  intro ε hε radius hρ
  have hε' : |ε|≤e := by simpa only [abs_of_pos hε.1] using hε.2
  exact native_slow_buffers_from_rank_ball seed «D» raw z m ρ sf θ d ds b g lo hi ε δ C code hf hiRef
    hn r κ hpos rank hr (solve ε hε').1 (works ε hε).2.2.1 radius hρ

/-- The radius can be priced after the coupling, the frame, its chart and
the terminal score floor have been fixed. The subsets cut out by the
elected slow buffers preserve those same frames and score tables. -/
theorem native_window_finite_buffered_terminal_atlas
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hn : 6400*(2048+1)≤n) (hr : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j))
    (sw : Fin 2 → M → ℝ) (w : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n («D».beforePulse+1) → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := 𝓘(ℝ,CriticalEmbedding.E n)) pos «D».name raw w ρ sf θ sw K O d ds η)
    (paid : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f, ∃ e κ : ℝ, 0<e ∧ 0<κ ∧ ∀ ε∈Ioc 0 e,
      nativeTerminalScoreFloor «D» raw z m ρ sf θ d ds b g (lo := lo) (hi := hi) δ C code ε κ ∧
      ∃ (T : Atlas) (J : T.ids → Marks → Eu (2*n-1) →L[ℝ] PencilStressCoordinates n),
        (∀ i, ContDiffOn ℝ ∞ (J i) (T.U i)) ∧
        (∀ (i : T.ids) (y : Marks) (hy : y∈T.K i),
          let B := nativeAtlasMeasuredTable «D» raw z m ρ θ d ds b δ C code ε T i y hy
          (J i y).range=B.ker ∧ Injective (J i y) ∧ Surjective B) ∧
        (∀ (i : T.ids) (y : Marks) (hy : y∈T.K i) (primal : Basis (Fin n) ℝ (Eu n)),
          nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i y hy primal) ∧
        ∀ radius>0, nativeCompressionBufferAt seed «D» raw z m ρ sf θ d ds lo hi ε δ C code radius := by
  obtain ⟨seed,e,he,hbuf⟩ := native_basic_window_finite_compression_seeds «D» raw z m ρ sf θ d ds b g
    lo hi δ C code hf hiRef (by omega) hr installed.layout.flag_selector_smooth
    installed.layout.selector_smooth installed.layout.donor_smooth paid
  obtain ⟨e',κ,he',hκ,atlas⟩ := native_window_finite_frames_and_terminal_inputs «D» raw z m ρ sf θ sw d ds
    b g δ C code hn hr w K O η installed paid
  refine ⟨seed,min e e',κ,lt_min he he',hκ,?_⟩
  intro ε hε
  have hε₁ : ε∈Ioc 0 e := ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  have hε₂ : ε∈Ioc 0 e' := ⟨hε.1,hε.2.trans (min_le_right _ _)⟩
  obtain ⟨hfloor,T,J,hJs,hJ,hterm⟩ := atlas ε hε₂
  exact ⟨hfloor,T,J,hJs,hJ,hterm,hbuf ε hε₁⟩

end Original

end CriticalEmbedding.SignedPencils.P03
