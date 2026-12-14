import CriticalEmbedding.Coefficients.NativeGaussianParameterJets
import CriticalEmbedding.Coefficients.NativeGaussianPriceFloors

/-! Price the actual Gaussian arrays on compact chart pullbacks, rectangular
parameter windows and the original moving coordinates. A lower bound on the
image is read at exactly the points where the derivatives were priced. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1800000
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n

section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b:=basisArg) (P:=patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation "Gamma" => Fin (n/(17*96))

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))}
variable {ha : (q,a)∈P.rawSource}
  {imm : ∀ y,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f y)} {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)}
variable {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker} {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
variable {F : RegularSignedGroupFamily (X:=CriticalEmbedding.E n →L[ℝ] ℝ) (E:=Fin (n-1) → ℝ) (J:=Fin (4*n))
      (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
variable (prog : P.RawSignedProgram b q a ha imm (onto:=onto) (τ:=τ) (sign:=sign)
    (plane:=plane) (pivot:=pivot) F)
variable {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
  (basis : (x : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (μ x).1.1)
  (coords : (x : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))) → Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) (μ x).1.1))

local notation "Z" => ((Parameter×ChartSpace)×CubicKernelCoordinates (AtCompression q a ha imm).ker)

variable {b P}

/-- A pointwise floor on every compact core pulls back through a continuous
map. The derivative bound already concerns this particular map. -/
private theorem compact_floor_and_pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set Y) (floor : Y → ℝ → Prop) (K : Set X) (ψ : X → Y)
    (compact : IsCompact K) (continuous : ContinuousOn ψ K) (maps : MapsTo ψ K U)
    (low : ∀ S : Set Y, IsCompact S → S ⊆ U → ∃ κ : ℝ, 0 < κ ∧ ∀ w∈S, floor w κ)
    {cost : ℝ → Prop} (high : ∃ c : ℝ, 0 < c ∧ cost c) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ (∀ x∈K, floor (ψ x) κ) ∧ cost c := by
  have inner : ψ '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact maps hx
  obtain ⟨κ,hκ,lower⟩ := low (ψ '' K) (compact.image_of_continuousOn continuous) inner
  obtain ⟨c,hc,upper⟩ := high
  exact ⟨κ,c,hκ,hc,fun x hx => lower (ψ x) ⟨x,hx,rfl⟩,upper⟩

/-- Reassociate the rectangular parameter window only for the floor.
The charged derivatives are the partial derivatives on the original slices. -/
private theorem compact_floor_and_slices {U X Y : Type*} [TopologicalSpace U]
    [TopologicalSpace X] [TopologicalSpace Y] (S : Set ((U × X) × Y))
    (floor : (U × X) × Y → ℝ → Prop) (A : Set U) (K : Set (X × Y))
    (ca : IsCompact A) (ck : IsCompact K) (within : ∀ p∈A,∀ x∈K,((p,x.1),x.2)∈S)
    (low : ∀ T : Set ((U × X) × Y), IsCompact T → T ⊆ S → ∃ κ : ℝ, 0 < κ ∧ ∀ w∈T, floor w κ)
    {cost : ℝ → Prop} (high : ∃ c : ℝ, 0 < c ∧ cost c) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ (∀ p∈A,∀ x∈K,floor ((p,x.1),x.2) κ) ∧ cost c := by
  let repack (v : U × X × Y) := ((v.1,v.2.1),v.2.2)
  have cont : Continuous repack :=
    (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have maps : MapsTo repack (A ×ˢ K) S := fun v hv => within v.1 hv.1 v.2 hv.2
  obtain ⟨κ,c,hκ,hc,lower,upper⟩ :=
    compact_floor_and_pullback S floor (A ×ˢ K) repack (ca.prod ck) cont.continuousOn maps low high
  exact ⟨κ,c,hκ,hc,fun p hp x hx => lower (p,x) ⟨hp,hx⟩,upper⟩

/-- The original signed and span floors survive a genuine chart pullback,
with the derivative price for that very pullback, on its full compact core. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_gaussian_pullback_prices_and_floors
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (order : ℕ) (ψ : X→Z) (K V : Set X) (compact : IsCompact K) (opened : IsOpen V) (within : K⊆V)
    (smooth : ContDiffOn ℝ ∞ ψ V) (maps : MapsTo ψ V prog.region) :
    ∃ κ price : ℝ,0<κ ∧ 0<price ∧
      (∀ x∈K,∃ hx : (ψ x).1∈P.rawSource,prog.floorAt (ψ x) hx κ) ∧
      (∀ i k,k≤order → ∀ x∈K,
        ‖iteratedFDeriv ℝ k (prog.gaussianProduct names basis coords i ∘ ψ) x‖≤price) ∧
      (∀ k,k≤order → ∀ x∈K,‖iteratedFDeriv ℝ k
        (P.continuedGaussianTarget b q a ha imm names basis coords prog.u prog.right prog.left ∘ ψ) x‖≤price) := by
  have high := prog.compact_gaussian_pullback_jets names basis coords width spray hf hflag
    hsite hinner hsol gonto order ψ K V compact opened within smooth maps
  exact compact_floor_and_pullback prog.region (fun w κ => ∃ hx : w.1∈P.rawSource,prog.floorAt w hx κ)
    K ψ compact (smooth.continuousOn.mono within) (fun _ hx => maps (within hx))
    (prog.compact_floors width spray hf hflag hsite) high

local notation "Spatial" => (ChartSpace × CubicKernelCoordinates (AtCompression q a ha imm).ker)

/-- The fixed-parameter derivative prices and all four floors hold together
for the original compact raw family and marked core, with the same program. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_gaussian_fixed_parameter_prices_and_floors
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (order : ℕ) (A : Set Parameter) (K : Set Spatial) (compactA : IsCompact A) (compactK : IsCompact K)
    (within : ∀ p∈A,∀ x∈K,((p,x.1),x.2)∈prog.region) :
    ∃ κ price : ℝ,0<κ ∧ 0<price ∧
      (∀ p∈A,∀ x∈K,∃ hx : (p,x.1)∈P.rawSource,prog.floorAt ((p,x.1),x.2) hx κ) ∧
      (∀ i k,k≤order → ∀ p∈A,∀ x∈K,
        ‖iteratedFDeriv ℝ k (fun y : Spatial => prog.gaussianProduct names basis coords i ((p,y.1),y.2)) x‖≤price) ∧
      (∀ k,k≤order → ∀ p∈A,∀ x∈K,‖iteratedFDeriv ℝ k
        (fun y : Spatial => P.continuedGaussianTarget b q a ha imm names basis coords
          prog.u prog.right prog.left ((p,y.1),y.2)) x‖≤price) := by
  have high := prog.compact_gaussian_fixed_parameter_jets names basis coords width spray hf
    hflag hsite hinner hsol gonto order A K compactA compactK within
  exact compact_floor_and_slices prog.region (fun w κ => ∃ hx : w.1∈P.rawSource,prog.floorAt w hx κ)
    A K compactA compactK within (prog.compact_floors width spray hf hflag hsite) high

/-- The cost through order k includes the prices at each order from zero
to k. This permits later restrictions in order without changing the core. -/
private theorem monotone_gaussian_prices {Q : ℕ → ℝ → Prop}
    (buy : ∀ k,∃ c>0,Q k c) (increase : ∀ k c d,c≤d → Q k c → Q k d) :
    ∃ price : ℕ → ℝ,Monotone price ∧ (∀ k,0<price k) ∧ ∀ k,Q k (price k) := by
  classical
  choose c pos paid using buy
  let price (k : ℕ) := ∑ i ∈ Finset.range (k+1),c i
  have le (k : ℕ) : c k≤price k :=
    Finset.single_le_sum (f:=c) (fun i _ => (pos i).le) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  refine ⟨price,?_,fun k => (pos k).trans_le (le k),fun k => increase k _ _ (le k) (paid k)⟩
  intro k l h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    (fun i _ _ => (pos i).le)

/-- One nondecreasing sequence bounds the actual products and target on K
with the appointed frames, without a regularity assumption on those frames. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_gaussian_jet_prices
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (K : Set Z) (compact : IsCompact K) (within : K⊆prog.region) :
    ∃ price : ℕ → ℝ,Monotone price ∧ (∀ k,0<price k) ∧
      ∀ k,prog.gaussianJetBounds names basis coords k K (price k) := by
  apply monotone_gaussian_prices (Q:=fun k => prog.gaussianJetBounds names basis coords k K)
  · intro k
    exact prog.compact_gaussian_jets names basis coords width spray hf hflag hsite hinner
      hsol gonto k K compact within
  · intro k c d le paid
    exact MaterialKernelPatch.RawSignedProgram.gaussianJetBounds.mono prog names basis coords
      (order:=k) (K:=K) le paid

#print axioms MaterialKernelPatch.RawSignedProgram.compact_gaussian_jet_prices
#print axioms MaterialKernelPatch.RawSignedProgram.compact_gaussian_pullback_prices_and_floors
#print axioms MaterialKernelPatch.RawSignedProgram.compact_gaussian_fixed_parameter_prices_and_floors

end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
