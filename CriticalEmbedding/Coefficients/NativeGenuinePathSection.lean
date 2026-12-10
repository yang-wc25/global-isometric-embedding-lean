import CriticalEmbedding.Coefficients.NativeSmallPathOpen
import CriticalEmbedding.Coefficients.NativeSphereFillings

/-! # Material section of genuine small-to-enlarged paths

The finite-cover section theorem and the explicit deformation retraction
apply to the same actual path endpoints, polynomial samples, and slow slab.
The globally selected time-zero values hence satisfy the original weak
equations at every mark with zero auxiliary polynomial.
-/
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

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
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe D.atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe D raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε g
local notation "sol" => terminalSolvedScalars D raw z m ρ θ ds ε
local notation "Read" => ambientRead D raw z sf ds
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) b D raw z sf ds seed m ρ θ d δ C ε'

variable (e : GlobalPolynomialEndpoint.UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (code := code) (f := f) b D raw z sf ds seed m ρ θ d δ C ε)
  («λ₀» : ℝ) (R : OldLine n → M × Icc lo hi → ℝ) (hR : ∀ i y,0<R i y)

local notation "Ept" => materialEndpoint (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ)
  (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
  (lo := lo) (hi := hi) (f := f) (seed := seed) (e := e) («λ₀» := «λ₀») R hR
local notation "Pol" => (e.samples → G →L[ℝ] Amb)
local notation "Vary" => Variables (OldLine n) EC Pol
local notation "Point" => (Slo × Vary) × unitInterval
local notation "Good" => materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) D raw z m ρ sf θ d ds ε δ C e.fourier

local notation "TruePath" y:max => {p : C(unitInterval,Arr × Pol) // Endpoint.Genuine (Ept y) (Good y) p}
local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ)

include g in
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
    (code := code) (seed := seed) (g := g) (e := e) («λ₀» := «λ₀») (R := R) (hR := hR)
    rc href imm hf hflag hsite hinner hs paid
  exact ColorCarrier.material_section_of_sphere_nullhomotopies ord O openO
    (fun y => ColorCarrier.sphereNullhomotopies_of_equiv (Endpoint.fiberEquiv (Ept y) (Good y)) (spheres y))

include g in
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
    ∃ A : Slo → Arr,SmallEndpoint.Bare (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds ε δ C f radius A := by
  obtain ⟨H,hH⟩ := material_section_of_genuine_paths b D raw z m ρ sf θ d ds ε δ C code seed g e «λ₀» R hR ord
    rc href imm hf hflag hsite hinner hs paid spheres
  exact bare_of_path_section (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
    (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed)
    (e := e) («λ₀» := «λ₀») (R := R) (hR := hR) radius rc radEq href imm H H.continuous hH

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
  obtain ⟨A,hA⟩ := bare_of_genuine_path_spheres b D raw z m ρ sf θ d ds ε δ C code seed g e «λ₀» R hR
    ord radius rc radEq href imm hf hflag hsite hinner hs paid spheres
  obtain ⟨V,B,L,op,slab,price,smooth,energy,rank,solves⟩ := SmallEndpoint.smooth_small_endpoint
    b D raw z m ρ sf θ d ds ε δ C code g f radius A ord hA href imm rad (fun y i => radEq i y ▸ hR i y)
    hf hflag hsite hinner hs paid (η := 1) zero_lt_one
  exact ⟨V,B,L,op,slab,price,smooth,energy,fun y => (rank y).2,solves⟩

/-- Select the coupling and polynomial endpoint before choosing the radii.
Nullhomotopies of the genuine fibers at that endpoint supply a continuous
section over the slab and hence smooth small coefficients for every accuracy. -/
theorem choose_smooth_small_endpoint_of_genuine_path_spheres
    (hn : 11≤n) (ord : lo≤hi)
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hcut : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (full : NativeMainlineWindow (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z m ρ sf θ d ds b g lo hi δ C) (upper : ℝ) (hu : 0<upper) :
    ∃ ε∈Ioo 0 upper, ∃ κ : ℝ, 0<κ ∧
      NativeMainlineGeometry (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) D raw z m ρ sf θ d ds b g lo hi δ C ε κ ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b g D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
      ∃ endpoint : Endp ε,
        let good := materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
          (code := code) (f := f) D raw z m ρ sf θ d ds ε δ C endpoint.fourier
        let held := originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
        let project := heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε g
        ∀ (radius : OldLine n → M × ℝ → ℝ) (rad : ∀ i, ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i))
          (positive : ∀ i (y : Slo), 0<radius i (y.1,y.2.val)),
          let atPoint := materialEndpoint (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
            (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi)
            (f := f) (seed := seed) (e := endpoint) («λ₀» := endpoint.threshold)
            (fun i (w : Slo) => radius i (w.1,w.2.val)) positive
          (∀ y : Slo, ColorCarrier.SphereNullhomotopies (n+1)
            {p : C(unitInterval,Arr × (endpoint.samples → G →L[ℝ] Amb)) // (atPoint y).Genuine (good y) p}) →
          ∃ H : C(Slo,Variables (OldLine n) EC (endpoint.samples → G →L[ℝ] Amb)),
            (∀ y, (atPoint y).Admissible (good y) (H y)) ∧
            ∃ A : Slo → Arr, SmallEndpoint.Bare (n := n) (M := M) (pos := pos) (Nmin := Nmin)
              (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds ε δ C f radius A ∧
              ∀ η : ℝ, 0<η → ∃ (O : Set (M × ℝ)) (B : M × ℝ → Arr) (L : ℝ),
                IsOpen O ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ O ∧ 0<L ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B O ∧
                (∀ y∈O, ∀ i, (∀ v, energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
                (∀ y : Slo, ‖B (y.1,y.2.val)-A y‖<η ∧ allFourRankThree (B (y.1,y.2.val))) ∧
                (∀ (k : Marks) (v : Nrm k.1), ∃ t : G, ‖t‖≤L*‖v‖ ∧ ∃ Q : (held k).ker,
                  (Q : Old k.1)=project k (ProbeRetraction.original D k.1 t) ∧
                  SmallEndpoint.weak D raw z m ρ sf θ d ds ε δ C code f (B (k.1,k.2.2.val)) k Q=v) := by
  obtain ⟨ε,hε,κ,hκ,geometry,mixed,kernel,hs,paid,⟨endpoint⟩⟩ :=
    GlobalPolynomialEndpoint.choose_mixed_uniform_endpoint_with_smooth_solution
      b D raw z sf ds seed m ρ θ d δ C code g hn hf hflag hsite hcut href imm full upper hu
  refine ⟨ε,hε,κ,hκ,geometry,mixed,kernel,endpoint,?_⟩
  intro good held project radius rad positive atPoint spheres
  let restricted (i : OldLine n) (y : Slo) := radius i (y.1,y.2.val)
  have rc (i : OldLine n) : Continuous (restricted i) :=
    (rad i).continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨H,admissible⟩ := material_section_of_genuine_paths (b := b) (D := D) (raw := raw) (z := z) (m := m)
    (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (lo := lo) (hi := hi) (f := f) (seed := seed) (g := g) (e := endpoint) («λ₀» := endpoint.threshold)
    (R := restricted) (hR := positive) ord rc href imm hf hflag hsite hcut hs paid spheres
  refine ⟨H,admissible,?_⟩
  exact smooth_small_endpoint_of_path_section (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ)
    (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (lo := lo) (hi := hi) (f := f) (seed := seed) (e := endpoint) g ord radius rad positive href imm
    hf hflag hsite hcut hs paid H H.continuous admissible

/-- Choose one finite polynomial before prescribing the radii. At every
multiplier beyond the resulting radius-dependent threshold, its endpoint is
good throughout the slab. Genuine sphere fillings at that multiplier supply
the continuous path section and the small coefficients at every accuracy. -/
theorem choose_prescribed_radii_smooth_endpoint_of_genuine_path_spheres
    (hn : 11≤n) (ord : lo≤hi)
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hcut : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (full : NativeMainlineWindow (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z m ρ sf θ d ds b g lo hi δ C) (upper : ℝ) (hu : 0<upper) :
    ∃ ε∈Ioo 0 upper, ∃ κ : ℝ, 0<κ ∧
      NativeMainlineGeometry (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) D raw z m ρ sf θ d ds b g lo hi δ C ε κ ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b g D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
      ∃ endpoint : Endp ε,
        let good := materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
          (code := code) (f := f) D raw z m ρ sf θ d ds ε δ C endpoint.fourier
        let held := originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
        let project := heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε g
        ∀ (radius : OldLine n → M × ℝ → ℝ) (rad : ∀ i, ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i))
          (positive : ∀ i (y : Slo), 0<radius i (y.1,y.2.val)),
          ∃ μ ηR : ℝ, 0<μ ∧ 0<ηR ∧ (∀ i (y : Slo),ηR<radius i (y.1,y.2.val)) ∧
            ∀ scale≥μ,
              let atPoint := materialEndpoint (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
                (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi)
                (f := f) (seed := seed) (e := endpoint) («λ₀» := scale)
                (fun i (w : Slo) => radius i (w.1,w.2.val)) positive
              (∀ y : Slo, ((atPoint y).value,(atPoint y).poly) ∈ good y) ∧
              ((∀ y : Slo, ColorCarrier.SphereNullhomotopies (n+1)
                {p : C(unitInterval,Arr × (endpoint.samples → G →L[ℝ] Amb)) // (atPoint y).Genuine (good y) p}) →
              ∃ H : C(Slo,Variables (OldLine n) EC (endpoint.samples → G →L[ℝ] Amb)),
                (∀ y, (atPoint y).Admissible (good y) (H y)) ∧
                ∃ A : Slo → Arr, SmallEndpoint.Bare (n := n) (M := M) (pos := pos) (Nmin := Nmin)
                  (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds ε δ C f radius A ∧
                  ∀ η : ℝ, 0<η → ∃ (O : Set (M × ℝ)) (B : M × ℝ → Arr) (L : ℝ),
                    IsOpen O ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ O ∧ 0<L ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B O ∧
                    (∀ y∈O, ∀ i, (∀ v, energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
                    (∀ y : Slo, ‖B (y.1,y.2.val)-A y‖<η ∧ allFourRankThree (B (y.1,y.2.val))) ∧
                    (∀ (k : Marks) (v : Nrm k.1), ∃ t : G, ‖t‖≤L*‖v‖ ∧ ∃ Q : (held k).ker,
                      (Q : Old k.1)=project k (ProbeRetraction.original D k.1 t) ∧
                      SmallEndpoint.weak D raw z m ρ sf θ d ds ε δ C code f (B (k.1,k.2.2.val)) k Q=v)) := by
  obtain ⟨ε,hε,κ,hκ,geometry,mixed,kernel,hs,paid,endpoint,thresholds⟩ :=
    choose_prescribed_radii_endpoint_with_solution (b := b) (D := D) (raw := raw) (z := z) (m := m)
      (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code)
      (lo := lo) (hi := hi) (f := f) (seed := seed) (g := g) hn hf hflag hsite hcut href imm full upper hu
  refine ⟨ε,hε,κ,hκ,geometry,mixed,kernel,endpoint,?_⟩
  intro good held project radius rad positive
  let restricted (i : OldLine n) (y : Slo) := radius i (y.1,y.2.val)
  have rc (i : OldLine n) : Continuous (restricted i) :=
    (rad i).continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨μ,ηR,hμ,hηR,floorRad,endpointGood⟩ := thresholds restricted rc positive
  refine ⟨μ,ηR,hμ,hηR,floorRad,?_⟩
  intro scale hscale atPoint
  refine ⟨endpointGood scale hscale,?_⟩
  intro spheres
  obtain ⟨H,admissible⟩ := material_section_of_genuine_paths (b := b) (D := D) (raw := raw) (z := z)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (lo := lo) (hi := hi) (f := f) (seed := seed) (g := g) (e := endpoint) («λ₀» := scale)
    (R := restricted) (hR := positive) ord rc href imm hf hflag hsite hcut hs paid spheres
  obtain ⟨A,hA⟩ := bare_of_path_section (b := b) (D := D) (raw := raw) (z := z) (m := m)
    (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (lo := lo) (hi := hi) (f := f) (seed := seed) (e := endpoint) («λ₀» := scale) (R := restricted)
    (hR := positive) radius rc (fun _ _ => rfl) href imm H H.continuous admissible
  refine ⟨H,admissible,A,hA,?_⟩
  intro η hη
  exact SmallEndpoint.smooth_small_endpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (code := code) b D raw z m ρ sf θ d ds ε δ C g f radius A ord hA
    href imm rad (fun y i => positive i y) hf hflag hsite hcut hs paid hη

#print axioms material_section_of_genuine_paths
#print axioms bare_of_genuine_path_spheres
#print axioms smooth_small_of_genuine_path_spheres
#print axioms choose_smooth_small_endpoint_of_genuine_path_spheres
#print axioms choose_prescribed_radii_smooth_endpoint_of_genuine_path_spheres

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

