import CriticalEmbedding.Coefficients.NativeOriginalGraphSelection
import CriticalEmbedding.Coefficients.NativeCubicFrameCover
import CriticalEmbedding.Coefficients.NativeCubicHighNode

/-! A single rotation in the original smooth coefficient field is
selected after the actual endpoint, its independent radii, and the
material kernel atlas. It retains all current graph derivatives as well
as the simultaneous four-direction exclusion on every chart. -/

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
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ Model) («D» : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => IM.prod 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "Time" ord y => (((y : UnitSlow).1,(sprayPulse lo hi ord y.2).val) : M×ℝ)
local notation "Coeffs" B ord => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius ord => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B radius ord => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)


open Module MeasureTheory CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped MeasureTheory

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "MarkModel" => (IM.prod (𝓡∂ 1)).prod 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Patch" e => MaterialKernelPatch «D» raw z m ρ sf θ d ds e δ C code (f := f)
local notation "D₄" => (n-1-96*96)
local notation "Directions" => (Fin 4 → RealRowCoordinates Cov)
local notation "Pivots" => (Fin 4 → Fin (Module.finrank ℝ Cov))
local notation "allPivots" => (fun (e : Pivots) (j : Fin 4) => originalMaterialPivot (X := Cov) (e j))

/-- The retained parameter is a rotation of this particular field. Its
four coordinate pivots run through the full finite menu, including
the independently chosen coordinate on each of the four directions. -/
def OriginalFourRotation (e : ℝ) (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) : Prop :=
  (∀ v : UnitMark,
    (∀ i,seedColumnEnergy (Ωat B radius ord (materialRawDecode q) v.1 i)=(Rads radius ord i v.1)^2) ∧
    (∀ i,3≤Module.finrank ℝ (Ωat B radius ord (materialRawDecode q) v.1 i).toLinearMap.range) ∧
    Surjective (SmallEndpoint.weak «D» raw z m ρ sf θ d ds e δ C code f
      (fun i => columnCoordinates (Ωat B radius ord (materialRawDecode q) v.1 (ℓ.symm i))) (sprayMark ord v)) ∧
    NativeCurrentKernelGraph «D» raw z m ρ sf θ d ds e δ C code (f := f) ord radius B (materialRawDecode q) v) ∧
  (∀ k : Marks,(∀ i,3≤Module.finrank ℝ
    (materialSpray (f := f) radius B (materialRawDecode q) (k.1,k.2.2) i).toLinearMap.range) ∧
    Surjective (materialCompression «D» raw z m ρ sf θ d ds e δ C code (f := f) radius B (materialRawDecode q) k)) ∧
  ∃ centers : Finset ((M×Angles)×M),∃ (U : (↥centers) → Set ChartSpace)
    (μ : (↥centers) → ChartSpace → UnitMark) (L : (↥centers) → Type)
    (charts : ∀ j : ↥centers,L j → Patch e ord radius B (μ j)),
    (∀ j,IsOpen (U j) ∧ ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞ (μ j) (U j)) ∧
    (∀ k : Marks,∃ j : ↥centers,∃ x∈U j,∃ l : L j,sprayMark ord (μ j x)=k ∧
      (q,x)∈(charts j l).rawSource) ∧
    ∀ (T : Set (Fin 4 → RealChartSpace D₄)) (φ : (Fin 4 → RealChartSpace D₄) → Directions)
      (x : Fin 4 → RealChartSpace D₄),IsOpen T → x∈T → ContDiffAt ℝ ∞ φ x →
      Injective (fderiv ℝ φ x) → ∃ w∈T,∀ j l (p : Pivots),
        (q,φ w)∉(charts j l).ambientFailures b (allPivots p) univ imm

/-- Each nonzero member of a four-tuple is in the active domain of one
of the simultaneous tests used in the actual physical election. -/
theorem original_four_pivots_cover (u : Fin 4 → Cov) (hu : ∀ j,u j≠0) :
    ∃ p : Pivots,∀ j,(allPivots p j).read (u j)≠0 := by
  choose p hp using fun j => originalMaterialPivot_nonzero (u j) (hu j)
  exact ⟨p,hp⟩

theorem elect_original_four_rotations_with_spray (ord : lo≤hi) (tail : 6400*(2048+1)≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (full : NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η) :
    ∃ t : ℝ,0<t ∧ ∀ e∈Ioc 0 t,∃ E : Endp e,
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0<radius i (y.1,y.2.val)) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
            (nativeGoodPairArrow «D» raw z m ρ sf θ d ds δ C code e y.1 y.2 E.fourier
              (fun i => radius i (y.1,y.2.val))))) ∧
          NativePhysicalSprayAt «D» raw z m ρ sf θ d ds e δ C code (f := f) ord radius B ∧
          ∀ (extra : Parameter → Prop), (∀ᵐ q : Parameter,extra q) →
            ∀ Vᵣ : Set Parameter,IsOpen Vᵣ → 0∈Vᵣ → ∃ q∈Vᵣ,extra q ∧
              OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e ord radius B imm q := by
  have basic := NativeMainlineWindow.basic «D» raw z m ρ sf θ d ds b g lo hi δ C code full
  have exactHeld := NativeBasicRankWindow.exact_held «D» raw z m ρ sf θ d ds b g lo hi δ C code basic
  obtain ⟨a,ha,fields⟩ := elect_original_kernel_graphs (seed := seed) (b := b) (g := g)
    ord (by omega) href imm hf hflag hsite hinner exactHeld
  obtain ⟨t₁,κ,h₁,hκ,floor⟩ :=
    NativeExactHeldWindow.original_optional_floor «D» raw z sf ds b m ρ θ d g lo hi δ C code exactHeld
  obtain ⟨κf,_,paid⟩ := full
  obtain ⟨_,_,t₂,_,h₂,_,_,_,_,_,_,geometry⟩ := paid
  refine ⟨min a (min t₁ t₂),lt_min ha (lt_min h₁ h₂),?_⟩
  intro e he
  obtain ⟨E,hE⟩ := fields e ⟨he.1,he.2.trans (min_le_left _ _)⟩
  have bd := he.2.trans (min_le_right a (min t₁ t₂))
  have cf := floor e (by rw [abs_of_pos he.1]; exact bd.trans (min_le_left _ _))
  have cg := (geometry e ⟨he.1,bd.trans (min_le_right _ _)⟩).2
  refine ⟨E,?_⟩
  intro radius rad hr
  obtain ⟨V,B,_,op,slab,_,smooth,norm,_,_,compare,spray,atlas,s,hs,graphs⟩ := hE radius rad hr
  refine ⟨V,B,op,slab,smooth,norm,compare,spray,?_⟩
  intro extra good openSet ho origin
  let decode := materialRawDecode (n := n)
  let W := openSet ∩ decode ⁻¹' Metric.ball (0:Raw) s
  have hW : IsOpen W := ho.inter (Metric.isOpen_ball.preimage decode.continuous)
  have zW : 0∈W := ⟨origin,by simpa only [Set.mem_preimage,map_zero,Metric.mem_ball,dist_self] using hs⟩
  let pick : Fin 2 ↪ Fin 96 := Fin.castLEEmb (by decide)
  obtain ⟨q,_,_,hq,hext,_,physical,rest⟩ :=
    elect_material_four_frame_fiber (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ)
      (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := e) (δ := δ) (C := C) (code := code) (g := g)
      ord radius B atlas tail imm hf hflag hsite hκ cg cf numeric sw K O η installed allPivots pick
      extra good W hW zW
  exact ⟨q,hq.1,hext,graphs (decode q) hq.2,physical,rest⟩

/-- The four-direction election with its original output ordering. -/
theorem elect_original_four_rotations (ord : lo≤hi) (tail : 6400*(2048+1)≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (full : NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η) :
    ∃ t : ℝ,0<t ∧ ∀ e∈Ioc 0 t,∃ E : Endp e,
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0<radius i (y.1,y.2.val)) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
            (nativeGoodPairArrow «D» raw z m ρ sf θ d ds δ C code e y.1 y.2 E.fourier
              (fun i => radius i (y.1,y.2.val))))) ∧
          ∀ (extra : Parameter → Prop), (∀ᵐ q : Parameter,extra q) →
            ∀ Vᵣ : Set Parameter,IsOpen Vᵣ → 0∈Vᵣ → ∃ q∈Vᵣ,extra q ∧
              OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e ord radius B imm q := by
  obtain ⟨t,ht,forCoupling⟩ := elect_original_four_rotations_with_spray
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (seed := seed) (b := b) (g := g)
    ord tail href imm hf hflag hsite hinner full numeric sw K O η installed
  refine ⟨t,ht,?_⟩
  intro e he
  obtain ⟨E,hE⟩ := forCoupling e he
  refine ⟨E,?_⟩
  intro radius rad hr
  obtain ⟨V,B,opened,slab,smooth,norm,compare,_,rotate⟩ := hE radius rad hr
  exact ⟨V,B,opened,slab,smooth,norm,compare,rotate⟩

#print axioms elect_original_four_rotations_with_spray
#print axioms original_four_pivots_cover
#print axioms elect_original_four_rotations
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
