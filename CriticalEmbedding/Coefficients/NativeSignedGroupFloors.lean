import CriticalEmbedding.Coefficients.NativeFullGroupNeighborhood

/-! Quantitative lower bounds on compact subsets of the elected material
and stress charts. Both the physical probe readings and the masked cubic
columns retain their original coordinate functions. -/

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module
open scoped Classical BigOperators ContDiff Topology

section Floors

variable {Z V I : Type*} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I]

theorem compact_positive_reading {Z : Type*} [TopologicalSpace Z] (K : Set Z)
    (compact : IsCompact K) (f : Z → ℝ) (cont : ContinuousOn f K) (pos : ∀ z∈K,0<f z) :
    ∃ c : ℝ,0<c ∧ ∀ z∈K,c≤f z := by
  by_cases inhabited : K.Nonempty
  · obtain ⟨x,hx,minimum⟩ := compact.exists_isMinOn inhabited cont
    exact ⟨f x,pos x hx,fun _ hy => minimum hy⟩
  · exact ⟨1,zero_lt_one,fun x hx => (inhabited ⟨x,hx⟩).elim⟩

theorem finite_reading_floor (p : I → ℝ) (hp : ∀ i,0<p i) :
    ∃ κ : ℝ,0<κ ∧ ∀ i,κ≤p i := by
  classical
  have each (s : Finset I) : ∃ κ : ℝ,0<κ ∧ ∀ i∈s,κ≤p i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨κ,hκ,h⟩ := ih
      refine ⟨min (p i) κ,lt_min (hp i) hκ,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | old
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (h j old)
  obtain ⟨κ,hκ,low⟩ := each Finset.univ
  exact ⟨κ,hκ,fun i => low i (Finset.mem_univ i)⟩

/-- The same lower singular value applies throughout the compact material
set, also when families are supplied in a fixed, nonorthonormal chart. -/
theorem compact_synthesis_floor (K : Set Z) (compact : IsCompact K) (row : Z → I → V)
    (cont : ∀ i,ContinuousOn (fun z => row z i) K)
    (ind : ∀ z∈K,LinearIndependent ℝ (row z)) :
    ∃ κ : ℝ,0<κ ∧ ∀ z∈K,∀ t : I → ℝ,‖t‖=1 → κ≤‖∑ i,t i • row z i‖ := by
  let sphere := Metric.sphere (0:I → ℝ) 1
  let value (p : Z×(I → ℝ)) := ‖∑ i,p.2 i • row p.1 i‖
  have compact' : IsCompact (K ×ˢ sphere) := compact.prod (isCompact_sphere _ _)
  have term (i : I) : ContinuousOn (fun p : Z×(I → ℝ) => p.2 i • row p.1 i) (K ×ˢ sphere) := by
    have coord : Continuous (fun p : Z×(I → ℝ) => p.2 i) := (continuous_apply i).comp continuous_snd
    exact coord.continuousOn.smul ((cont i).comp continuous_fst.continuousOn (fun _ h => h.1))
  have c : ContinuousOn value (K ×ˢ sphere) :=
    (continuousOn_finsetSum _ fun i _ => term i).norm
  have pos (p : Z×(I → ℝ)) (hp : p∈K ×ˢ sphere) : 0<value p := by
    apply norm_pos_iff.mpr
    intro zero
    have eq : p.2=0 := funext ((Fintype.linearIndependent_iff.mp (ind p.1 hp.1)) p.2 zero)
    have unit : ‖p.2‖=1 := by simpa only [sphere,Metric.mem_sphere,dist_zero_right] using hp.2
    rw [eq,norm_zero] at unit
    exact zero_ne_one unit
  obtain ⟨κ,hκ,estimate⟩ := compact_positive_reading _ compact' value c pos
  exact ⟨κ,hκ,fun z hz t ht => estimate (z,t) ⟨hz,by simpa only [sphere,Metric.mem_sphere,dist_zero_right] using ht⟩⟩

/-- The smallest eigenvalue of the masked column Gram is bounded below
on the unit dual sphere. A zero mask contributes its literal zero. -/
theorem compact_column_gram_floor [FiniteDimensional ℝ V]
    (K : Set Z) (compact : IsCompact K) (col : Z → I → V) (cont : ∀ i,ContinuousOn (fun z => col z i) K)
    (span : ∀ z∈K,Submodule.span ℝ (range (col z))=⊤) :
    ∃ κ : ℝ,0<κ ∧ ∀ z∈K,∀ χ : V →L[ℝ] ℝ,‖χ‖=1 → κ≤∑ i,(χ (col z i))^2 := by
  let S := Metric.sphere (0 : V →L[ℝ] ℝ) 1
  let W := K ×ˢ S
  let value (p : Z×(V →L[ℝ] ℝ)) := ∑ i,(p.2 (col p.1 i))^2
  have term (i : I) : ContinuousOn (fun p : Z×(V →L[ℝ] ℝ) => (p.2 (col p.1 i))^2) W := by
    have coord : ContinuousOn (fun p : Z×(V →L[ℝ] ℝ) => p.2) W := continuous_snd.continuousOn
    exact (coord.clm_apply ((cont i).comp continuous_fst.continuousOn (fun _ h => h.1))).pow 2
  have c : ContinuousOn value W := continuousOn_finsetSum _ fun i _ => term i
  have pos (p : Z×(V →L[ℝ] ℝ)) (hp : p∈W) : 0<value p := by
    refine lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ?_
    intro zero
    change 0 = value p at zero
    have each (i : I) : p.2 (col p.1 i)=0 := by
      have le : (p.2 (col p.1 i))^2≤value p :=
        Finset.single_le_sum (s := Finset.univ) (f := fun j => (p.2 (col p.1 j))^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (le.trans (le_of_eq zero.symm)) (sq_nonneg _))
    have all : Submodule.span ℝ (range (col p.1))≤p.2.ker :=
      Submodule.span_le.mpr (by
        rintro _ ⟨i,rfl⟩
        exact each i)
    rw [span p.1 hp.1] at all
    have gone : p.2=0 := ContinuousLinearMap.ext fun v => all (show v∈(⊤ : Submodule ℝ V) from trivial)
    have unit : ‖p.2‖=1 := by simpa only [S,Metric.mem_sphere,dist_zero_right] using hp.2
    rw [gone,norm_zero] at unit
    exact zero_ne_one unit
  obtain ⟨κ,hκ,estimate⟩ := compact_positive_reading W (compact.prod (isCompact_sphere _ _)) value c pos
  exact ⟨κ,hκ,fun z hz χ hχ => estimate (z,χ) ⟨hz,by simpa only [S,Metric.mem_sphere,dist_zero_right] using hχ⟩⟩

private theorem compact_joint_floor {G A B : Type*} [Fintype G] [FiniteDimensional ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (K : Set Z) (compact : IsCompact K)
    (val : Z → G → ℝ) (left : Z → G×Fin 96 → A) (weak : Z → G×Fin 2 → B) (col : Z → G → I → V)
    (cv : ∀ j,ContinuousOn (fun w => val w j) K) (pos : ∀ w∈K,∀ j,0<val w j)
    (cl : ∀ i,ContinuousOn (fun w => left w i) K) (li : ∀ w∈K,LinearIndependent ℝ (left w))
    (cw : ∀ i,ContinuousOn (fun w => weak w i) K) (wi : ∀ w∈K,LinearIndependent ℝ (weak w))
    (cc : ∀ j h,ContinuousOn (fun w => col w j h) K)
    (span : ∀ w∈K,∀ j,Submodule.span ℝ (range (col w j))=⊤) :
    ∃ κ : ℝ,0<κ ∧ ∀ w∈K,
      (∀ j,κ≤val w j) ∧
      (∀ t : G×Fin 96 → ℝ,‖t‖=1 → κ≤‖∑ i,t i • left w i‖) ∧
      (∀ t : G×Fin 2 → ℝ,‖t‖=1 → κ≤‖∑ i,t i • weak w i‖) ∧
      (∀ j,∀ χ : V →L[ℝ] ℝ,‖χ‖=1 → κ≤∑ h,(χ (col w j h))^2) := by
  have signed (j : G) := compact_positive_reading K compact (fun w => val w j)
    (cv j) (fun w hw => pos w hw j)
  choose sg hsg lowSign using signed
  obtain ⟨a,ha,eachS⟩ := finite_reading_floor sg hsg
  obtain ⟨b,hb,lowL⟩ := compact_synthesis_floor K compact left cl li
  obtain ⟨c,hc,lowW⟩ := compact_synthesis_floor K compact weak cw wi
  have cubic (j : G) := compact_column_gram_floor K compact (fun w => col w j)
    (cc j) (fun w hw => span w hw j)
  choose fC posC lowC using cubic
  obtain ⟨d,hd,eachC⟩ := finite_reading_floor fC posC
  let κ := min (min a b) (min c d)
  have ab : κ≤min a b := min_le_left _ _
  have cd : κ≤min c d := min_le_right _ _
  refine ⟨κ,lt_min (lt_min ha hb) (lt_min hc hd),?_⟩
  intro w hw
  exact ⟨fun j => (ab.trans (min_le_left _ _)).trans ((eachS j).trans (lowSign j w hw)),
    fun t ht => (ab.trans (min_le_right _ _)).trans (lowL w hw t ht),
    fun t ht => (cd.trans (min_le_left _ _)).trans (lowW w hw t ht),
    fun j χ hχ => (cd.trans (min_le_right _ _)).trans ((eachC j).trans (lowC j w hw χ hχ))⟩

end Floors

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section FloorSources
variable {Q B V K : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup K] [NormedSpace ℝ K]

private abbrev floorSourceModule (g : ℕ) :
    Module ℝ ((Q × (K →L[ℝ] K)) × (B × (Fin g → V))) := inferInstance

private theorem floorSourceInsert_smooth (q : Q) :
    ContDiff ℝ ∞ (fun x : B => ((q,ContinuousLinearMap.id ℝ K),(x,(0 : Fin 0 → V)))) :=
  contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)

private abbrev floorSourceSubspaceNorm {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (U : Submodule ℝ Y) : NormedSpace ℝ U := inferInstance

private abbrev floorSourceSubspaceFinite {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (U : Submodule ℝ Y) :
    FiniteDimensional ℝ U := inferInstance

end FloorSources


-- Use the same nested operator instances as augmented_direction_family.
-- Resolve them while the domain and range are still abstract.
private abbrev floorSourceFrameGroup {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance

private abbrev floorSourceFrameSpace {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance

section FloorDirections
attribute [local instance 2300] floorSourceFrameGroup floorSourceFrameSpace

private theorem floorSourcePullback {Z B X Y : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : B → X →L[ℝ] X →L[ℝ] Y) (inc : Z → B) (U : Set Z) (domain : Set B)
    (smooth : ContDiffOn ℝ ∞ A domain) (sm : ContDiff ℝ ∞ inc) (maps : MapsTo inc U domain) :
    ContDiffOn ℝ ∞ (A ∘ inc) U :=
  smooth.comp sm.contDiffOn maps

private theorem floorSignedSmooth {Z X Y K : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (pair : Y →L[ℝ] K →L[ℝ] ℝ) (A : Z → X →L[ℝ] X →L[ℝ] Y)
    {V : Set Z} (sm : ContDiffOn ℝ ∞ A V) (s : ℝ) (U : Set (Z × K))
    (adm : ∀ w ∈ U,w.1 ∈ V) (u : Z × K → X) (su : ContDiffOn ℝ ∞ u U) :
    ContinuousOn (fun w : Z × K => s * pair (A w.1 (u w) (u w)) w.2) U := by
  have rawSm : ContDiffOn ℝ ∞ (fun w : Z × K => A w.1) U :=
    sm.comp contDiffOn_fst adm
  exact ((contDiffOn_const (c := s)).mul ((pair.contDiff.comp_contDiffOn
    ((rawSm.clm_apply su).clm_apply su)).clm_apply contDiffOn_snd)).continuousOn

end FloorDirections

private theorem floorLeftIndependent {K V W H I : Type*}
    [AddCommMonoid K] [Module ℝ K] [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W] [AddCommMonoid H] [Module ℝ H]
    (enc : K ≃ₗ[ℝ] V) (move : K ≃ₗ[ℝ] W) (tensor : W ≃ₗ[ℝ] H) (l : I → V)
    (ind : LinearIndependent ℝ (fun i => tensor (move (enc.symm (l i))))) :
    LinearIndependent ℝ l :=
  LinearIndependent.of_comp (enc.symm.trans (move.trans tensor)).toLinearMap ind

private theorem floorWeakIndependent {U V X I J : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup X] [Module ℝ X]
    (d : Module.Basis I ℝ U) (T : U →ₗ[ℝ] V) (onto : Surjective T) (e : X →ₗ[ℝ] V)
    (L : J → Module.Dual ℝ V) (ind : LinearIndependent ℝ (fun i => (L i).comp e))
    (values : J → I → ℝ) (eq : ∀ i, weakBasisRead d T (L i) = values i) :
    LinearIndependent ℝ values := by
  have free : LinearIndependent ℝ L := LinearIndependent.of_comp e.dualMap ind
  let R := weakBasisRead d T
  have ker : LinearMap.ker R = ⊥ := LinearMap.ker_eq_bot.mpr (weakBasisRead_injective d T onto)
  have independent := free.map' R ker
  have rows : R ∘ L = values := funext eq
  rw [← rows]
  exact independent

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
end
attribute [local instance] oldNorm oldSpace oldFinite

set_option quotPrecheck false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation:max "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation:max "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation:max "Pressed" ord:arg v:arg => (Hold (sprayMark ord v)).ker
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section MaterialPatchProofs
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance floorSourceBilinearGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance floorSourceBilinearSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance floorSourceOperatorGroup {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

private local instance floorSourceOperatorSpace {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "MarkKernel" => LinearMap.ker (ContinuousLinearMap.toLinearMap
  (MaterialKernelPatch.compression P (MaterialKernelPatch.center P)))

private local instance floorSourceKernelSpace : NormedSpace ℝ ↥(MarkKernel) :=
  floorSourceSubspaceNorm (Y := ↥P.domain) MarkKernel

private local instance floorSourceKernelFinite : FiniteDimensional ℝ ↥(MarkKernel) :=
  floorSourceSubspaceFinite (Y := ↥P.domain) MarkKernel

private local instance floorSourceAugmentedModule (g : ℕ) : Module ℝ (P.schurAugmentedSource g) :=
  floorSourceModule (Q := Parameter) (K := ↥(MarkKernel)) (B := ChartSpace) (V := Cov) g

local notation:max "Velocities" P:arg => (Label → Nrm (μ (P).center.2).1.1)
local notation:max "Point" P:arg => (ChartSpace×Velocities P)
local notation:max "BaseOp" P:arg => ((P).compression (P).center)
local notation:max "ModelKer" P:arg => (BaseOp P).ker
local notation:max "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation:max "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

private local instance fullNeighborhoodFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation:max "Kmark" s:arg => sprayMark ord (μ (s).1)
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

/-- The signed physical quadratic value, evaluated on the transported
tested stress. The encoded stress is converted back into the material
fiber at the point where the sign is read. -/
def MaterialKernelPatch.signedRoomValue (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (t : CubicKernelCoordinates (AtCompression q a ha imm).ker) (s : ℝ) (u : Cov) : ℝ :=
  let mark := MarkAt q x
  let cot := P.cotangentReindex mark (P.within_support (materialRawDecode (n := n) q,x) hx)
  let tensor := P.nativeStressAtMark b q x hx imm
    (P.stress_between_marks b q a ha x hx imm ((cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm t))
  s * originalSquare (I := IM) (sprayMark ord (μ x)).1 (cot u) tensor.val

set_option maxHeartbeats 900000 in
private theorem MaterialKernelPatch.fixed_reading_independent
    (q : Parameter) (x : ChartSpace) (hx : (q,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {J : Type*} (u : J → Cov) (v : J → Cov)
    (onto : Surjective (AtCompression q x hx imm))
    (right : ∀ i,v i∈rightAt (Forms b P (MarkAt q x)) (AtCompression q x hx imm) (u i))
    (ind : LinearIndependent ℝ (fun i => P.physicalWeakReading b q (MarkAt q x)
      (P.within_support (materialRawDecode (n := n) q,x) hx) imm onto (u i) ⟨v i,right i⟩)) :
    LinearIndependent ℝ (fun i => P.weakBasisValues b q x (u i) (v i)) := by
  let s := MarkAt q x
  let hs := P.within_support (materialRawDecode (n := n) q,x) hx
  let C' := AtCompression q x hx imm
  let Y := Forms b P s
  let read := fun i => weakReading Y C' onto (u i) ⟨v i,right i⟩
  let T := P.formEquiv b s hs
  exact floorWeakIndependent (finBasis ℝ P.domain) (C'.comp T.toLinearMap)
    (onto.comp T.surjective) (P.normalCoord s imm).toLinearMap read ind
    (fun i => P.weakBasisValues b q x (u i) (v i))
    (fun i => P.weakBasisValues_read b q x hx imm onto (u i) ⟨v i,right i⟩)

/-- All physically calibrated quantitative tests at one point of the
same window. The left and weak tests use the complete fixed array of
coordinates, while the cubic test retains every label. -/
def MaterialKernelPatch.groupChartFloor (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (t : CubicKernelCoordinates (AtCompression q a ha imm).ker) (s κ : ℝ)
    (u : G → Cov) (r : G → Fin 2 → Cov) (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (col : G → Label → Table) : Prop :=
  (∀ j,κ≤P.signedRoomValue b q a ha x hx imm t s (u j)) ∧
  (∀ v : G×Fin 96 → ℝ,‖v‖=1 → κ≤‖∑ i,v i • l i.1 i.2‖) ∧
  (∀ v : G×Fin 2 → ℝ,‖v‖=1 → κ≤‖∑ i,v i • P.weakBasisValues b q x (u i.1) (r i.1 i.2)‖) ∧
  (∀ j,∀ χ : Table →L[ℝ] ℝ,‖χ‖=1 → κ≤∑ h,(χ (col j h))^2)

section FloorChartOperators
attribute [local instance 2300] floorSourceFrameGroup floorSourceFrameSpace

set_option maxHeartbeats 1200000 in
/-- Perform the sole conversion from the augmented source to the chart
before estimating the diagonal reading. The equivalence and source membership
here are the ones used in the final family statement. -/
private theorem MaterialKernelPatch.floorChartOperators
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let U := {x : ChartSpace | (q,x)∈P.rawSource}
    let C₀ := AtCompression q a ha imm
    let W₀ := Forms b P (MarkAt q a)
    let Y₀ := CubicKernelCoordinates (Module.Dual ℝ C₀.ker)
    ∃ A : ChartSpace → Cov →L[ℝ] (Cov →L[ℝ] Y₀),
      ContDiffOn ℝ ∞ A U ∧ A a = originalDirectionOperator W₀ C₀ ∧
      ∀ (x : ChartSpace) (hx : (q,x)∈P.rawSource),
        let C' := AtCompression q x hx imm
        let W' := Forms b P (MarkAt q x)
        let e := P.stress_between_marks b q a ha x hx imm
        ∀ u : Cov, (A x u).ker = rightAt W' C' u ∧
          ∀ (v : Cov) (Q : C₀.ker),
            (cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)).symm (A x u v) Q =
              pencilAt W' C' u v (e Q) := by
  intro U C₀ W₀ Y₀
  let inc := P.signedMarkInput q
  have source := P.signedMarkInput_in q a ha
  refine Exists.elim (P.augmented_direction_family b (d₀ := 0) (inc a) source imm hf hflag hsite) ?_
  intro A cert
  have sm : ContDiff ℝ ∞ inc :=
    floorSourceInsert_smooth (Q := Parameter) (B := ChartSpace) (K := ↥(MarkKernel)) (V := Cov) q
  have maps : MapsTo inc U (P.augmentedDomain 0) := fun x hx => P.signedMarkInput_in q x hx
  refine ⟨A ∘ inc,floorSourcePullback (B := P.schurAugmentedSource 0) (Z := ChartSpace) (X := Cov) (Y := Y₀)
    A inc U (P.augmentedDomain 0) cert.1 sm maps,cert.2.1,?_⟩
  intro x hx
  exact cert.2.2 (inc x) (P.signedMarkInput_in q x hx)

end FloorChartOperators

section FloorReadings
attribute [local instance 2300] floorSourceFrameGroup floorSourceFrameSpace

-- Evaluate the actual sign via the measured functional on the same
-- decoded tensor. This comparison does not depend on a compact set.
set_option maxHeartbeats 1000000 in
private theorem MaterialKernelPatch.floorChartValues
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf j))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (sign : ℝ) :
    let C₀ := AtCompression q a ha imm
    let Z := ChartSpace × CubicKernelCoordinates C₀.ker
    ∃ value : Z → Cov → ℝ,
      (∀ (U : Set Z), (∀ w ∈ U,(q,w.1)∈P.rawSource) → ∀ u : Z → Cov, ContDiffOn ℝ ∞ u U →
        ContinuousOn (fun w => value w (u w)) U) ∧
      ∀ (w : Z) (h : (q,w.1)∈P.rawSource) u,
        value w u = P.signedRoomValue b q a ha w.1 h imm w.2 sign u := by
  intro C₀ Z
  refine Exists.elim (P.floorChartOperators b q a ha imm hf hflag hsite) ?_
  intro A cert
  refine ⟨fun w u => sign * coefficientPair C₀.ker (A w.1 u u) w.2,
    floorSignedSmooth (coefficientPair C₀.ker) A cert.1 sign,?_⟩
  intro w h u
  let s := MarkAt q w.1
  let k := sprayMark ord (μ w.1)
  let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) q,w.1) h)
  let encoded := (cubicKernelCoordinatesEquiv C₀.ker).symm w.2
  let tested := P.stress_between_marks b q a ha w.1 h imm encoded
  let nativeMap := P.nativeStressAtMark b q w.1 h imm
  let σ := Stress.referenceNormalSprayStressQuadratic IM M k.1
  have physical := (P.compression_pencil_reads b q s h imm).choose_spec.1 tested u u
  exact congrArg (fun y : ℝ => sign * y)
    ((coefficientPair_apply C₀.ker (A w.1 u u) w.2).trans
      (((cert.2.2 w.1 h u).2 u encoded).trans
        (physical.trans (HeldPencil.bilinear_diagonal σ (nativeMap tested).val (cot u)))))

end FloorReadings

set_option maxHeartbeats 1000000 in
private theorem MaterialKernelPatch.floorPoint
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (t : CubicKernelCoordinates (AtCompression q a ha imm).ker) (sign : ℝ)
    (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (u : G → Cov) (r : G → Fin 2 → Cov) (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (col : G → Label → Table) (actual : P.fullGroupAt b q a ha x hx imm t sign plane pivot u r l col) :
    (∀ j,0 < P.signedRoomValue b q a ha x hx imm t sign (u j)) ∧
    LinearIndependent ℝ (fun i : G × Fin 96 => l i.1 i.2) ∧
    LinearIndependent ℝ (fun i : G × Fin 2 => P.weakBasisValues b q x (u i.1) (r i.1 i.2)) ∧
    ∀ j,Submodule.span ℝ (range (col j)) = ⊤ := by
  refine ⟨fun j => (actual.2.2.1 j).2.2.1,?_,?_⟩
  · exact floorLeftIndependent (cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker)
      (P.stress_between_marks b q a ha x hx imm) (P.nativeStressAtMark b q x hx imm)
      (fun i : G × Fin 96 => l i.1 i.2) actual.1
  · refine Exists.elim actual.2.2.2 ?_
    intro onto existsRight
    refine Exists.elim existsRight ?_
    intro right rows
    exact ⟨P.fixed_reading_independent b q x hx imm
      (fun i : G × Fin 2 => u i.1) (fun i => r i.1 i.2) onto
      (fun i => right i.1 i.2) rows.1,fun j => (rows.2.2.2 j).1⟩

set_option maxHeartbeats 1300000 in
/-- The same continued physical groups on the original chart have one
strict margin on every compact subset. All price statements use the
same directions, left bases, weak readings, and masked cubic columns. -/
theorem MaterialKernelPatch.compact_full_group_floors
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf j))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    let Z := ChartSpace×CubicKernelCoordinates C₀.ker
    ∀ (onto : Surjective C₀) (τ : C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
      (F : RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label) (Forms b P (MarkAt q a)) C₀ onto τ sign plane
        (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n),
      ∃ (V : Set Z) (u : G → Z → Cov) (r : G → Z → Fin 2 → Cov)
        (l : G → Z → Fin 96 → CubicKernelCoordinates C₀.ker) (col : Z → G → Label → Table),
        IsOpen V ∧ (a,cubicKernelCoordinatesEquiv C₀.ker τ)∈V ∧
        (∀ j,let c := (a,cubicKernelCoordinatesEquiv C₀.ker τ)
          u j c=(F.mark j).u ∧ (∀ i,r j c i=((F.mark j).rightPair i).val) ∧
            ∀ i,l j c i=cubicKernelCoordinatesEquiv C₀.ker ((F.mark j).leftVector i)) ∧
        (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
          (∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧
          (∀ i,ContDiffOn ℝ ∞ (fun w => P.weakBasisValues b q w.1 (u j w) (r j w i)) V) ∧
          ∀ h,ContDiffOn ℝ ∞ (fun w => col w j h) V) ∧
        (∀ w∈V,∃ hx : (q,w.1)∈P.rawSource,
          P.fullGroupAt b q a ha w.1 hx imm w.2 sign plane pivot (fun j => u j w) (fun j => r j w)
            (fun j => l j w) (col w)) ∧
        ∀ K : Set Z,IsCompact K → K⊆V → ∃ κ : ℝ,0<κ ∧ ∀ w (hw:w∈K),∃ hx : (q,w.1)∈P.rawSource,
          P.groupChartFloor b q a ha w.1 hx imm w.2 sign κ (fun j => u j w) (fun j => r j w)
            (fun j => l j w) (col w) := by
  intro C₀ Z onto τ sign plane pivot F
  have nh := P.full_group_neighborhood b room q a ha imm hf hflag hsite onto τ sign plane pivot F
  unfold MaterialKernelPatch.fullGroupNeighborhood at nh
  refine Exists.elim nh ?_
  intro V dirs
  refine Exists.elim dirs ?_
  intro u rights
  refine Exists.elim rights ?_
  intro r lefts
  refine Exists.elim lefts ?_
  intro l tables
  refine Exists.elim tables ?_
  intro col info
  have sm := info.2.2.2.1
  have groups := info.2.2.2.2
  refine ⟨V,u,r,l,col,info.1,info.2.1,info.2.2.1,sm,groups,?_⟩
  refine Exists.elim (P.floorChartValues b q a ha imm hf hflag hsite sign) ?_
  intro value cert K compact sub
  let hx (w : Z) (hw : w∈K) := (groups w (sub hw)).choose
  have tests (w : Z) (hw : w∈K) :=
    P.floorPoint b q a ha w.1 (hx w hw) imm w.2 sign plane pivot
      (fun j => u j w) (fun j => r j w) (fun j => l j w) (col w) (groups w (sub hw)).choose_spec
  let val (w : Z) (j : G) := value w (u j w)
  let left (w : Z) (i : G×Fin 96) := l i.1 w i.2
  let weak (w : Z) (i : G×Fin 2) := P.weakBasisValues b q w.1 (u i.1 w) (r i.1 w i.2)
  have same (w : Z) (hw : w∈K) (j : G) :
      val w j=P.signedRoomValue b q a ha w.1 (hx w hw) imm w.2 sign (u j w) :=
    cert.2 w (hx w hw) (u j w)
  have lower := compact_joint_floor (Z := Z) («G» := G) (I := Label) (V := Table)
    (A := CubicKernelCoordinates C₀.ker) (B := Fin (Module.finrank ℝ P.domain) → ℝ)
    K compact val left weak col
    (fun j => cert.1 K hx (u j) (((sm j).1).mono sub))
    (fun w hw j => lt_of_lt_of_eq ((tests w hw).1 j) (same w hw j).symm)
    (fun i => ((sm i.1).2.2.1 i.2).continuousOn.mono sub) (fun w hw => (tests w hw).2.1)
    (fun i => ((sm i.1).2.2.2.1 i.2).continuousOn.mono sub) (fun w hw => (tests w hw).2.2.1)
    (fun j h => ((sm j).2.2.2.2 h).continuousOn.mono sub) (fun w hw => (tests w hw).2.2.2)
  refine Exists.elim lower ?_
  intro κ bound
  have low := bound.2
  refine ⟨κ,bound.1,?_⟩
  intro w hw
  exact ⟨hx w hw,fun j => ((low w hw).1 j).trans (le_of_eq (same w hw j)),(low w hw).2⟩

end MaterialPatchProofs

#print axioms compact_positive_reading
#print axioms finite_reading_floor
#print axioms compact_synthesis_floor
#print axioms compact_column_gram_floor
#print axioms MaterialKernelPatch.signedRoomValue
#print axioms MaterialKernelPatch.groupChartFloor
#print axioms MaterialKernelPatch.compact_full_group_floors

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
