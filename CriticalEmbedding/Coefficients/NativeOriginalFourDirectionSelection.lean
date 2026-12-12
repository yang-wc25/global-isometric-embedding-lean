import CriticalEmbedding.Coefficients.NativeOriginalGraphSelection
import CriticalEmbedding.Coefficients.NativeCubicFrameCover
import CriticalEmbedding.Coefficients.NativeCubicHighNode
import CriticalEmbedding.Coefficients.NativeRegularCubicPencil

/-! A single rotation in the original smooth coefficient field is
selected after the actual endpoint, its independent radii, and the
material kernel atlas. It retains all current graph derivatives as well
as the simultaneous four-direction exclusion on every chart. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option quotPrecheck false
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
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

section
open MeasureTheory
open scoped MeasureTheory

private theorem fourSelection_ranges {a b x : ℝ}
    (h : x ∈ Ioc (0:ℝ) (min a b)) :
    x ∈ Ioc (0:ℝ) a ∧ x ∈ Ioc (0:ℝ) b :=
  ⟨⟨h.1,h.2.trans (min_le_left _ _)⟩,h.1,h.2.trans (min_le_right _ _)⟩

private theorem fourSelection_neighborhood {X : Type*} {Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (decode : X ≃L[ℝ] Y) {V : Set X} (opened : IsOpen V) (origin : 0 ∈ V)
    {s : ℝ} (hs : 0 < s) :
    IsOpen (V ∩ decode ⁻¹' Metric.ball (0:Y) s) ∧ (0:X) ∈ V ∩ decode ⁻¹' Metric.ball (0:Y) s := by
  refine ⟨opened.inter (Metric.isOpen_ball.preimage decode.continuous),origin,?_⟩
  simpa only [Set.mem_preimage,map_zero,Metric.mem_ball,dist_self] using hs

private theorem fourSelection_threshold {k : ℕ} (h : nativeComplexDirectionThreshold ≤ k) :
    1000000000 ≤ k ∧ 6400*(2048+1) ≤ k ∧ 2 ≤ k := by
  have tail : 1000000000 ≤ k :=
    (by decide : 1000000000 ≤ (2*(100*13603)+1)^2).trans ((le_max_right _ _).trans h)
  exact ⟨tail,(by decide : 6400*(2048+1) ≤ 1000000000).trans tail,
    (by decide : 2 ≤ 1000000000).trans tail⟩

end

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) b «D» raw z sf ds seed m ρ θ d δ C ε'


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd (y : UnitSlow)))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)


open Module MeasureTheory CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped MeasureTheory

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "MarkModel" => ModelWithCorners.prod (ModelWithCorners.prod IM (𝓡∂ 1)) 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Patch" e:arg => MaterialKernelPatch «D» raw z m ρ sf θ d ds e δ C code (f := f)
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
    (∀ i,seedColumnEnergy ((Ωat B radius ord) (materialRawDecode (n := n) q) v.1 i)=((Rads radius ord) i v.1)^2) ∧
    (∀ i,3≤Module.finrank ℝ ((Ωat B radius ord) (materialRawDecode (n := n) q) v.1 i).toLinearMap.range) ∧
    Surjective (SmallEndpoint.weak «D» raw z m ρ sf θ d ds e δ C code f
      (fun i => columnCoordinates ((Ωat B radius ord) (materialRawDecode (n := n) q) v.1 ((sprayLabel n).symm i))) (sprayMark ord v)) ∧
    NativeCurrentKernelGraph «D» raw z m ρ sf θ d ds e δ C code (f := f) ord radius B (materialRawDecode (n := n) q) v) ∧
  (∀ k : Marks,(∀ i,3≤Module.finrank ℝ
    (materialSpray (f := f) radius B (materialRawDecode (n := n) q) (k.1,k.2.2) i).toLinearMap.range) ∧
    Surjective (materialCompression «D» raw z m ρ sf θ d ds e δ C code (f := f) radius B (materialRawDecode (n := n) q) k)) ∧
  ∃ centers : Finset ((M×Angles)×M),∃ (U : (↥centers) → Set ChartSpace)
    (μ : (↥centers) → ChartSpace → UnitMark) (L : (↥centers) → Type)
    (charts : ∀ j : ↥centers,L j → (Patch e) ord radius B (μ j)),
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
    (full : NativeMainlineWindow (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        «D» raw z m ρ sf θ d ds b g lo hi δ C code)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η) :
    ∃ t : ℝ,0<t ∧ ∀ e∈Ioc 0 t,∃ E : Endp e,
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0<radius i (y.1,y.2.val)) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
            (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
              (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C e y.1 y.2 E.fourier
              (fun i => radius i (y.1,y.2.val))))) ∧
          NativePhysicalSprayAt «D» raw z m ρ sf θ d ds e δ C code (f := f) ord radius B ∧
          ∀ (extra : Parameter → Prop), (∀ᵐ q : Parameter,extra q) →
            ∀ Vᵣ : Set Parameter,IsOpen Vᵣ → 0∈Vᵣ → ∃ q∈Vᵣ,extra q ∧
              OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e ord radius B imm q := by
  have basic := NativeMainlineWindow.basic (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      «D» raw z m ρ sf θ d ds b g lo hi δ C code full
  have exactHeld := NativeBasicRankWindow.exact_held (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      «D» raw z m ρ sf θ d ds b g lo hi δ C code basic
  obtain ⟨a,ha,fields⟩ := elect_original_kernel_graphs (lo:=lo) (hi:=hi) (f:=f)
    b «D» raw z m ρ sf θ d ds δ C code seed g ord ((by decide : 100 ≤ 6400*(2048+1)).trans tail)
    href imm hf hflag hsite hinner exactHeld
  -- The same coupling supplies the original floor and the frame geometry.
  obtain ⟨t,κframe,κ,ht,_,hκ,works⟩ :=
    NativeMainlineWindow.original_floor_and_geometry (I := IM) (M := M) (n := n)
      (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code full
  refine ⟨min a t,lt_min ha ht,?_⟩
  intro e he
  obtain ⟨heField,heWindow⟩ := fourSelection_ranges he
  obtain ⟨E,hE⟩ := fields e heField
  obtain ⟨cg,cf,_⟩ := works e heWindow
  refine ⟨E,?_⟩
  intro radius rad hr
  obtain ⟨V,B,_,op,slab,_,smooth,norm,_,_,compare,spray,atlas,s,hs,graphs⟩ := hE radius rad hr
  refine ⟨V,B,op,slab,smooth,norm,compare,spray,?_⟩
  intro extra good openSet ho origin
  let decode := materialRawDecode (n := n)
  let W := openSet ∩ decode ⁻¹' Metric.ball (0:Raw) s
  have nearZero := fourSelection_neighborhood decode ho origin hs
  let pick : Fin 2 ↪ Fin 96 := Fin.castLEEmb (by decide : 2 ≤ 96)
  obtain ⟨q,_,_,hq,hext,_,physical,rest⟩ :=
    elect_material_four_frame_fiber (F := Pivots) (κ := κ) (κframe := κframe)
      (lo := lo) (hi := hi) (f := f)
      (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ)
      (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := e) (δ := δ) (C := C) (code := code) (g := g)
      ord radius B atlas tail imm hf hflag hsite hκ cg cf numeric sw K O η installed allPivots pick
      extra good W nearZero.1 nearZero.2
  exact ⟨q,hq.1,hext,graphs (decode q) hq.2,physical,rest⟩

/-- The four-direction election with its original output ordering. -/
theorem elect_original_four_rotations (ord : lo≤hi) (tail : 6400*(2048+1)≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (full : NativeMainlineWindow (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        «D» raw z m ρ sf θ d ds b g lo hi δ C code)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η) :
    ∃ t : ℝ,0<t ∧ ∀ e∈Ioc 0 t,∃ E : Endp e,
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0<radius i (y.1,y.2.val)) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
            (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
              (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C e y.1 y.2 E.fourier
              (fun i => radius i (y.1,y.2.val))))) ∧
          ∀ (extra : Parameter → Prop), (∀ᵐ q : Parameter,extra q) →
            ∀ Vᵣ : Set Parameter,IsOpen Vᵣ → 0∈Vᵣ → ∃ q∈Vᵣ,extra q ∧
              OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e ord radius B imm q := by
  obtain ⟨t,ht,forCoupling⟩ := elect_original_four_rotations_with_spray
    (lo := lo) (hi := hi) (f := f)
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


section RegularRotation

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open RewrittenPrefix MaterialDirection

private local instance regularRotationFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- The original four-frame election chooses one rotation for every physical
mark. In the actual chart at each mark, every normalized regular direction
has an analytic sheet and the compressed complex pencil has the original
one- and two-direction bounds. The velocity is the second component of the
same raw readout. -/
theorem elect_original_regular_cubic_sheets (hn : nativeComplexDirectionThreshold ≤ n)
    (ord : lo ≤ hi) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (full : NativeMainlineWindow (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        «D» raw z m ρ sf θ d ds b g lo hi δ C code)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (upper : ℝ) (hu : 0 < upper) :
    100*(13603*(Nat.sqrt n+1)) < n ∧
    ∃ e ∈ Ioo 0 upper, ∃ (κ : ℝ) (E : Endp e), 0 < κ ∧
      NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        «D» raw z m ρ sf θ d ds b g lo hi δ C code e κ ∧
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0 < radius i (y.1,y.2.val)) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr), IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ (y : Slo) k, 2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
            (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
              (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C e y.1 y.2 E.fourier
              (fun i => radius i (y.1,y.2.val))))) ∧
          NativePhysicalSprayAt «D» raw z m ρ sf θ d ds e δ C code (f := f) ord radius B ∧
          ∀ (extra : Parameter → Prop), (∀ᵐ q : Parameter, extra q) →
            ∀ R : Set Parameter, IsOpen R → 0∈R → ∃ q∈R, extra q ∧
              OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e ord radius B imm q ∧
              ∀ mark : Marks, ∃ (μ : ChartSpace → UnitMark) (v : ChartSpace) (P : (Patch e) ord radius B μ),
                sprayMark ord (μ v)=mark ∧ ∃ hq : (q,v)∈P.rawSource,
                  let s := (v,(P.rawRead (q,v)).2)
                  let hs := P.within_support (materialRawDecode (n := n) q,v) hq
                  let W := materialCubicHeld (MaterialKernelPatch.cubicOperator (b := b) (P := P) s)
                  let C₀ := P.cubicCompression b q s hs imm
                  let A := Submodule.span ℝ (range (P.cubicBeta s))
                  ∃ (c : «D».atlas.centers) (hx : (μ v).1.1 ∈ (extChartAt IM (c : M)).source),
                    «D».atlas.bump c (μ v).1.1=1 ∧
                    let basis := (materialCoframe b hx).map (P.cotangentReindex s hs).symm
                    let residual := cubicComplexResidual basis W C₀
                    finrank ℝ C₀.ker=n ∧
                    (∀ reg : RetainedBasicRegister,
                      let columns := (nativeBasicFirstMatrix (I := IM) (n := n) (M := M) (pos := pos) «D» raw (μ v).1.1
                        (materialChartBasis b hx) reg).map (algebraMap ℝ ℂ)
                      let basic := Submodule.span ℂ (range columns.col)
                      ∀ Q ∈ residual, Q ≠ 0 →
                        97*n/100 ≤ Q.rank ∧ 9*finrank ℂ basic <
                          10*finrank ℂ ((Matrix.toBilin (Pi.basisFun ℂ (Fin n)) Q).restrict basic).range) ∧
                    (∀ a : Fin n → ℂ, a≠0 → finrank ℂ
                      (complexPencilRadical residual (Submodule.span ℂ ({a} : Set _))) ≤
                        n-1+13603*(Nat.sqrt n+1)) ∧
                    (∀ a : Fin 2 → Fin n → ℂ, LinearIndependent ℂ a → finrank ℂ
                      (complexPencilRadical residual (Submodule.span ℂ (range a))) ≤
                        13603*(Nat.sqrt n+1)) ∧
                    ∀ (i : Fin (finrank ℝ Cov)) (u : Cov), (originalMaterialPivot (X := Cov) i).read u=1 →
                      finrank ℝ (rightAt W C₀ u)=96 → Surjective (intrinsicTerminalSchur W A C₀ u) →
                    ∃ (φ : RealChartSpace D₄ → Cov) (S : Set (RealChartSpace D₄)),
                      IsOpen S ∧ 0∈S ∧ φ 0=u ∧ AnalyticOnNhd ℝ φ S ∧
                      (∀ y∈S,Injective (fderiv ℝ φ y)) ∧
                      (∀ y∈S,(originalMaterialPivot (X := Cov) i).read (φ y)=1) ∧
                      (∀ y∈S,finrank ℝ (rightAt W C₀ (φ y))=96) ∧
                      (∀ y∈S,Surjective (intrinsicTerminalSchur W A C₀ (φ y))) ∧
                      ∃ (J : Type) (_ : Countable J),
                        Nonempty (IntrinsicCubicBadCharts W C₀ (P.cubicBeta s) (P.cubicMask s) φ S J) := by
  have dimensions := fourSelection_threshold hn
  have tail := dimensions.1
  obtain ⟨t,ht,rotate⟩ := elect_original_four_rotations_with_spray
    (lo := lo) (hi := hi) (f := f)
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (seed := seed) (b := b)
    (g := g) ord dimensions.2.1 href imm hf hflag hsite hinner full numeric sw K O η installed
  obtain ⟨e,he,κ,hκ,geometry,atMark⟩ :=
    NativeMainlineWindow.complex_directions (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      «D» raw hf z m ρ sf θ d ds b g lo hi δ C code full
      (min upper t) (lt_min hu ht)
  obtain ⟨E,fields⟩ := rotate e ⟨he.1,he.2.le.trans (min_le_right _ _)⟩
  refine ⟨nativeComplexDirectionThreshold_fee hn,e,⟨he.1,he.2.trans_le (min_le_left _ _)⟩,κ,E,hκ,geometry,?_⟩
  intro radius rad hr
  obtain ⟨V,B,op,slab,sm,col,compare,spray,select⟩ := fields radius rad hr
  refine ⟨V,B,op,slab,sm,col,compare,spray,?_⟩
  intro extra good R hR h₀
  obtain ⟨q,hq,accepted,rotation⟩ := select extra good R hR h₀
  refine ⟨q,hq,accepted,rotation,?_⟩
  obtain ⟨centers,U,μ,L,charts,_,represented,avoid⟩ := rotation.2.2
  intro mark
  obtain ⟨j,v,_,l,original,src⟩ := represented mark
  refine ⟨μ j,v,charts j l,original,src,?_⟩
  intro s hs W C₀ A
  let P := charts j l
  have onto := P.compression_onto_on_rawSource b g imm geometry q s src
  have dim : finrank ℝ C₀.ker=n :=
    (P.original_direction_geometry b g dimensions.2.2 imm geometry q s src onto).2.2.1
  obtain ⟨c,hx,hp,same,subspace,bounds⟩ := P.complex_direction_geometry b imm q s src
    (atMark (sprayMark ord (μ j v))).2
  obtain ⟨one,two⟩ := bounds _ subspace
  have inOriginal := subspace.trans same.le
  refine ⟨c,hx,hp,dim,?_,one,two,?_⟩
  · intro reg columns basic Q hQ nz
    exact ((geometry.2.2 (sprayMark ord (μ j v))).2.2.2.1 c hx reg)
      Q (inOriginal hQ) nz
  intro i u normed rank schur
  refine P.original_regular_direction_bad_charts b g tail imm geometry q s src rfl onto
    (originalMaterialPivot (X := Cov) i) ?_ u normed rank schur
  intro T φ x hT ht hφ hi
  obtain ⟨w,hw,simultaneous⟩ := avoid T φ x hT ht hφ hi
  exact ⟨w,hw,simultaneous j l (fun _ => i)⟩

end RegularRotation

#print axioms OriginalFourRotation
#print axioms fourSelection_ranges
#print axioms fourSelection_neighborhood
#print axioms fourSelection_threshold
#print axioms elect_original_regular_cubic_sheets
#print axioms elect_original_four_rotations_with_spray
#print axioms original_four_pivots_cover
#print axioms elect_original_four_rotations
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
