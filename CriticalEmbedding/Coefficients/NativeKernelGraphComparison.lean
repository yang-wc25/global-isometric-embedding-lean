import CriticalEmbedding.Coefficients.NativeMovingKernelAtlas
import CriticalEmbedding.Coefficients.NativeGoodPairSequence
import CriticalEmbedding.Coefficients.NativeOptionalKernelCharts

/-! Election of a single family of original coefficient tables on the
entire slow slab. The retained pair comparison is supplied for each
actual Fourier endpoint and each prescribed radius at the same positive
coupling. The moving kernel atlas and the current graph readings are
both constructed on this elected table. -/

noncomputable section

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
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

private theorem kernelGraphBudget {a b c d e : ℝ}
    (h : e ∈ Ioc (0:ℝ) (min (min a b) (min c d))) :
    e ∈ Ioc (0:ℝ) a ∧ e ∈ Ioc (0:ℝ) b ∧ |e| ≤ c ∧ |e| ≤ d ∧ e ∈ Ioc (0:ℝ) d := by
  have ab : e ≤ min a b := h.2.trans (min_le_left _ _)
  have cd : e ≤ min c d := h.2.trans (min_le_right _ _)
  rw [abs_of_pos h.1]
  exact ⟨⟨h.1,ab.trans (min_le_left _ _)⟩,⟨h.1,ab.trans (min_le_right _ _)⟩,
    cd.trans (min_le_left _ _),cd.trans (min_le_right _ _),h.1,cd.trans (min_le_right _ _)⟩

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
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε':max => UniformEndpoint (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε'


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

-- The scale and the floor are uniform in the Fourier data. In particular
-- neither depends on the endpoint later chosen by the spray election.
/-- The graded comparison on the same retained mark and optional frames.
This is discharged by the full Thom comparison at the assembly boundary. -/
def NativeKernelGraphComparison : Prop :=
  ∀ (e κ : ℝ), NativeOptionalFramesOn (I := IM) (M := M) (n := n)
    (pos := pos) (Nmin := Nmin) (code := code)
    «D» raw z sf ds b m ρ θ d g lo hi δ C e κ →
    ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds e) →
      ∀ (y : Slo) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)
        (R : OldLine n → ℝ), (∀ i, 0 < R i) → ∀ k : ℕ, 2 ≤ k → k ≤ n+2 →
        IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
            (lo := lo) (hi := hi) (f := f) (code := code)
            «D» raw z m ρ sf θ d ds δ C e y.1 y.2 c R))

private theorem kernelGraphWindow (a : ℝ) (ha : 0 < a) (hn : 100 ≤ n)
    (imm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (compareAll : NativeKernelGraphComparison (lo := lo) (hi := hi) (f := f) b «D» raw z m ρ sf θ d ds δ C code g)
    (win : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ η κ : ℝ, 0 < η ∧ 0 < κ ∧ ∀ e ∈ Ioc (0 : ℝ) η,
      e ∈ Ioc (0 : ℝ) a ∧
      OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code e κ ∧
      ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
        (terminalSolvedScalars «D» raw z m ρ θ ds e) ∧
      (∀ k : Marks, Surjective (originalIntegerHeld (I := IM) (M := M) (n := n)
        (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ θ d ds δ C e k)) ∧
      ∀ (y : Slo) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)
        (R : OldLine n → ℝ), (∀ i, 0 < R i) → ∀ k : ℕ, 2 ≤ k → k ≤ n+2 →
        IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
            (lo := lo) (hi := hi) (f := f) (code := code)
            «D» raw z m ρ sf θ d ds δ C e y.1 y.2 c R)) := by
  obtain ⟨a₁,κ₁,ha₁,_,frames⟩ :=
    NativeExactHeldWindow.optional_frames (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) «D» raw z sf ds b m ρ θ d g lo hi δ C code hn hf hflag hsite hinner win
  obtain ⟨a₂,κ₂,ha₂,hκ₂,cost⟩ :=
    NativeExactHeldWindow.original_optional_floor (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) «D» raw z sf ds b m ρ θ d g lo hi δ C code win
  obtain ⟨_,_,a₃,_,ha₃,_,_,_,_,_,works,paid⟩ := win
  refine ⟨min (min a a₁) (min a₂ a₃),κ₂,lt_min (lt_min ha ha₁) (lt_min ha₂ ha₃),hκ₂,?_⟩
  intro e he
  obtain ⟨ea,ef,ec,es,ep⟩ := kernelGraphBudget he
  have hsol := (works e es).1
  refine ⟨ea,cost e ec,hsol,fun k => ((paid e ep).2.2.2 k).1.1,?_⟩
  exact compareAll e κ₁ (frames e ef) hsol

/-- Every prescribed radius uses the same elected endpoint and all
material and pulse marks. Each raw parameter in the certified ball
uses the same smooth coefficient field and actual weak kernel. -/
theorem elect_original_kernel_graphs_of_comparison (ord : lo≤hi) (hn : 100≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (compareAll : NativeKernelGraphComparison (lo := lo) (hi := hi) (f := f) b «D» raw z m ρ sf θ d ds δ C code g)
    (win : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ η : ℝ,0<η ∧ ∀ ε'∈Ioc 0 η,∃ E : Endp ε',
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0<radius i (y.1,y.2.val)) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr) (L : ℝ),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          0<L ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ y : Slo,allFourRankThree (B (y.1,y.2.val))) ∧
          (∀ (k : Marks) (v : Nrm k.1),∃ t : G,‖t‖≤L*‖v‖ ∧
            ∃ Q : (originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
              (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε' k).ker,
            (Q : Old k.1)=heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
              (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε' g k (ProbeRetraction.original «D» k.1 t) ∧
            SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε' δ C code f (B (k.1,k.2.2.val)) k Q=v) ∧
          (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
            (nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
            (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε' y.1 y.2 E.fourier
              (fun i => radius i (y.1,y.2.val))))) ∧
          NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε' δ C code (f := f) ord radius B ∧
          NativeMovingKernelAtlas «D» raw z m ρ sf θ d ds ε' δ C code (f := f) ord radius B ∧
          ∃ a : ℝ,0<a ∧ ∀ q∈Metric.ball (0:Raw) a,∀ v : UnitMark,
            (∀ i,seedColumnEnergy ((Ωat B radius ord) q v.1 i)=((Rads radius ord) i v.1)^2) ∧
            (∀ i,3≤Module.finrank ℝ ((Ωat B radius ord) q v.1 i).toLinearMap.range) ∧
            Surjective (SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε' δ C code f
              (fun i => columnCoordinates ((Ωat B radius ord) q v.1 ((sprayLabel n).symm i))) (sprayMark ord v)) ∧
            NativeCurrentKernelGraph «D» raw z m ρ sf θ d ds ε' δ C code (f := f) ord radius B q v := by
  obtain ⟨a,ha,elect⟩ := elect_physical_spray_from_original_comparison (b := b) («D» := «D»)
    (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds)
    (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi) (f := f) (seed := seed) (g := g)
    ord hn href imm hf hflag hsite hinner win
  obtain ⟨η,κ₂,hη,hκ₂,window⟩ := kernelGraphWindow (lo := lo) (hi := hi) (f := f)
    b «D» raw z m ρ sf θ d ds δ C code g a ha hn imm hf hflag hsite hinner compareAll win
  refine ⟨η,hη,?_⟩
  intro ε' he
  obtain ⟨ea,h₂,hsol,hh,allPairs⟩ := window ε' he
  obtain ⟨E,fields⟩ := elect ε' ea
  refine ⟨E,?_⟩
  intro radius rad hr
  have compare (y : Slo) :=
    allPairs y E.fourier (fun i => radius i (y.1,y.2.val)) (fun i => hr i y)
  refine Exists.elim (fields radius rad hr compare) ?_
  intro V hV
  refine Exists.elim hV ?_
  intro B hB
  refine Exists.elim hB ?_
  intro L data
  have op := data.1
  have slab := data.2.1
  have price := data.2.2.1
  have sm := data.2.2.2.1
  have norm := data.2.2.2.2.1
  have rank := data.2.2.2.2.2.1
  have solve := data.2.2.2.2.2.2.1
  have ball := data.2.2.2.2.2.2.2
  have hn₂ : 2 ≤ n := (by decide : 2 ≤ 100).trans hn
  refine ⟨V,B,L,op,slab,price,sm,norm,rank,solve,compare,ball,?_,?_⟩
  · refine moving_atlas_of_elected_field (f := f) (lo := lo) (hi := hi) «D» raw z m ρ sf θ d ds ε' δ C code g ord hn₂
      radius B V slab sm norm rank ?_ hr rad href imm hf hflag hsite hinner hsol hh hκ₂ h₂
    intro v w
    obtain ⟨_,_,Q,_,hQ⟩ := solve v w
    exact ⟨Q,hQ⟩
  · exact physical_spray_current_graphs (f := f) (lo := lo) (hi := hi) «D» raw z m ρ sf θ d ds ε' δ C code g
      ord hn₂ radius B imm hh hκ₂ h₂ ball

#print axioms kernelGraphBudget
#print axioms kernelGraphWindow
#print axioms elect_original_kernel_graphs_of_comparison
#print axioms NativeKernelGraphComparison
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
