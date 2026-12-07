import CriticalEmbedding.Coefficients.NativeSphereFillings

/-! # Material section of genuine small-to-enlarged paths

The finite-cover section theorem and the explicit deformation retraction
apply to the same actual path endpoints, polynomial samples, and slow slab.
The globally selected time-zero values hence satisfy the original weak
equations at every mark with zero auxiliary polynomial.
-/
noncomputable section

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ Model) (D : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe D.atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe D raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection D raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars D raw z m ρ θ ds ε
local notation "Read" => ambientRead D raw z sf ds
local notation "Endp" ε' => UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)

variable (e : Endp ε) (λ₀ : ℝ) (R : OldLine n → Slo → ℝ) (hR : ∀ i y,0<R i y)

local notation "Ept" => materialEndpoint (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ)
  (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
  (seed := seed) (e := e) (λ₀ := λ₀) R hR
local notation "Pol" => (e.samples → G →L[ℝ] Amb)
local notation "Vary" => Variables (OldLine n) EC Pol
local notation "Point" => (Slo × Vary) × unitInterval
local notation "Good" => materialGood D raw z m ρ sf θ d ds ε δ C code (f := f) e.fourier

local notation "TruePath" y => {p : C(unitInterval,Arr × Pol) // (Ept y).Genuine (Good y) p}
local notation "IS" => IM.prod 𝓘(ℝ,ℝ)

/-- Continuously select one ambient path over the entire slab from the
genuine physical fibers' sphere nullhomotopies. The selected variable has
the specified endpoint and its polynomial vanishes at the initial time. -/
theorem material_section_of_genuine_paths (ord : lo≤hi) (rc : ∀ i,Continuous (R i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hs : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ sol) (paid : ∀ k : Marks,Surjective (Hold k))
    (spheres : ∀ y : Slo,ColorCarrier.SphereNullhomotopies (n+1) (TruePath y)) :
    ∃ H : C(Slo,Vary),∀ y,(Ept y).Admissible (Good y) (H y) := by
  let O := {p : Slo × Vary | (Ept p.1).Admissible (Good p.1) p.2}
  have openO : IsOpen O := materialPathDomain_open (b := b) (D := D) (raw := raw) (z := z)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C)
    (code := code) (seed := seed) (g := g) (e := e) (λ₀ := λ₀) (R := R) (hR := hR)
    rc href imm hf hflag hsite hinner hs paid
  exact ColorCarrier.material_section_of_sphere_nullhomotopies ord O openO
    (fun y => ColorCarrier.sphereNullhomotopies_of_equiv (Endpoint.fiberEquiv (Ept y) (Good y)) (spheres y))

/-- The time-zero small matrices live in the given normal bundle, have the
prescribed individual radii and rank at least three, and solve every actual
weak Fourier row on the original held kernel. -/
theorem bare_of_genuine_path_spheres (ord : lo≤hi) (radius : OldLine n → M × ℝ → ℝ)
    (rc : ∀ i,Continuous (R i)) (radEq : ∀ i (y : Slo),R i y=radius i (y.1,y.2.val))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hs : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ sol) (paid : ∀ k : Marks,Surjective (Hold k))
    (spheres : ∀ y : Slo,ColorCarrier.SphereNullhomotopies (n+1) (TruePath y)) :
    ∃ A : Slo → Arr,SmallEndpoint.Bare D raw z m ρ sf θ d ds ε δ C code f radius A := by
  obtain ⟨H,hH⟩ := material_section_of_genuine_paths b D raw z m ρ sf θ d ds ε δ C code seed g e λ₀ R hR ord
    rc href imm hf hflag hsite hinner hs paid spheres
  exact bare_of_path_section (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
    (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed)
    (e := e) (λ₀ := λ₀) (R := R) (hR := hR) radius rc radEq href imm H H.continuous hH

/-- Smooth elected coefficients and a single genuine weak solve bound for
every mark and every pulse on the closed interval. No reference or budget
parameter is re-elected during selection, smoothing or normalization. -/
theorem smooth_small_of_genuine_path_spheres (ord : lo≤hi) (radius : OldLine n → M × ℝ → ℝ)
    (rc : ∀ i,Continuous (R i)) (radEq : ∀ i (y : Slo),R i y=radius i (y.1,y.2.val))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hs : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ sol) (paid : ∀ k : Marks,Surjective (Hold k))
    (spheres : ∀ y : Slo,ColorCarrier.SphereNullhomotopies (n+1) (TruePath y)) :
    ∃ (V : Set (M × ℝ)) (B : M × ℝ → Arr) (L : ℝ),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
      0<L ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
      (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
      (∀ y : Slo,allFourRankThree (B (y.1,y.2.val))) ∧
      (∀ (k : Marks) (v : Nrm k.1),∃ t : G,‖t‖≤L*‖v‖ ∧ ∃ Q : (Hold k).ker,
        (Q:Old k.1)=Proj k (ProbeRetraction.original D k.1 t) ∧
        SmallEndpoint.weak D raw z m ρ sf θ d ds ε δ C code f (B (k.1,k.2.2.val)) k Q=v) := by
  obtain ⟨A,hA⟩ := bare_of_genuine_path_spheres b D raw z m ρ sf θ d ds ε δ C code seed g e λ₀ R hR
    ord radius rc radEq href imm hf hflag hsite hinner hs paid spheres
  obtain ⟨V,B,L,op,slab,price,smooth,energy,rank,solves⟩ := SmallEndpoint.smooth_small_endpoint
    b D raw z m ρ sf θ d ds ε δ C code g f radius A ord hA href imm rad (fun y i => radEq i y ▸ hR i y)
    hf hflag hsite hinner hs paid (η := 1) zero_lt_one
  exact ⟨V,B,L,op,slab,price,smooth,energy,fun y => (rank y).2,solves⟩

#print axioms material_section_of_genuine_paths
#print axioms bare_of_genuine_path_spheres
#print axioms smooth_small_of_genuine_path_spheres

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
