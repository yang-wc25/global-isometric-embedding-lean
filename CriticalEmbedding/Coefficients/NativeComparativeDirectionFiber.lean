import CriticalEmbedding.Coefficients.NativeFourDirectionWindow
import CriticalEmbedding.Coefficients.NativeFourRotationComparison

/-! Joint election of the original integer, flags, detector, receiver
code, smooth coefficient field and positive-coupling rotation. The
integer remains selectable inside every prescribed open neighborhood
after the sites are fixed. The same field works for every later
positive-measure restriction of the spherical rotation parameters. -/

noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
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

section
open MeasureTheory
open scoped MeasureTheory

private theorem fourFiberKeepSites {Flag : Type*} {Switch : Type*} {Patch : Type*}
    {Mask : Type*} {Code : Type*}
    {old : Set Flag} {bank : Set Switch} {region : Set Code}
    {program : Flag → Flag → Prop} {tubes : Switch → Switch → Prop}
    {rows : Flag → Switch → Switch → Prop}
    {sites : Flag → Flag → Switch → Switch → Patch → Patch → Mask → Mask → ℝ → Prop}
    {copies : Patch → Mask → Mask → Prop} {detect : Flag → Switch → Mask → Code → Prop}
    {source target : Flag → Flag → Switch → Switch → Mask → Mask → Code → Prop}
    (given : ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
      program ρ sf ∧ tubes θ sw ∧ rows ρ θ sw ∧
      ∃ K O d ds η, sites ρ sf θ sw K O d ds η ∧ copies K d ds ∧
      ∃ code ∈ region, detect ρ θ d code ∧ source ρ sf θ sw d ds code)
    (extend₀ : ∀ ρ sf θ sw, program ρ sf → ∀ K O d ds η, sites ρ sf θ sw K O d ds η →
      ∀ code, source ρ sf θ sw d ds code → target ρ sf θ sw d ds code) :
    ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
      program ρ sf ∧ tubes θ sw ∧ rows ρ θ sw ∧
      ∃ K O d ds η, sites ρ sf θ sw K O d ds η ∧ copies K d ds ∧
      ∃ code ∈ region, detect ρ θ d code ∧ target ρ sf θ sw d ds code := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,ht,hr,K,O,d,ds,η,hs,hc,code,hcode,hd,pick⟩ := given
  exact ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,ht,hr,K,O,d,ds,η,hs,hc,code,hcode,hd,
    extend₀ ρ sf θ sw prog K O d ds η hs code pick⟩

private theorem fourFiberKeepInteger {Z : Type*} {Choices : Type*}
    {member candidate main₀ mixed directions paid : Z → Choices → Prop}
    (pick : ∃ z m, member z m ∧ candidate z m ∧ main₀ z m ∧ mixed z m ∧ paid z m)
    (rotate : ∀ z m, main₀ z m → directions z m) :
    ∃ z m, member z m ∧ candidate z m ∧ main₀ z m ∧ mixed z m ∧ directions z m ∧ paid z m := by
  obtain ⟨z,m,hz,hc,hm,hx,hp⟩ := pick
  exact ⟨z,m,hz,hc,hm,hx,rotate z m hm,hp⟩

private theorem fourFiberMapRegions {OldSet : Type*} {BankSet : Type*} {Numbers : Type*}
    {Jet : Type*} {Region : Type*} {oldOK : OldSet → Prop} {bankOK library₀ : BankSet → Prop}
    {rewritten : OldSet → BankSet → Numbers → Jet → Prop} {basic₀ : Jet → Prop}
    {positive : Region → Prop} {source target : OldSet → BankSet → Numbers → Jet → Region → Prop}
    (given : ∃ old, oldOK old ∧ ∃ bank, bankOK bank ∧ library₀ bank ∧
      ∃ w t, rewritten old bank w t ∧ basic₀ t ∧
        ∀ region, positive region → source old bank w t region)
    (liftFiber : ∀ old bank w t region, source old bank w t region → target old bank w t region) :
    ∃ old, oldOK old ∧ ∃ bank, bankOK bank ∧ library₀ bank ∧
      ∃ w t, rewritten old bank w t ∧ basic₀ t ∧
        ∀ region, positive region → target old bank w t region := by
  obtain ⟨old,ho,bank,hb,lib,w,t,hs,hr,every⟩ := given
  exact ⟨old,ho,bank,hb,lib,w,t,hs,hr,
    fun region hp => liftFiber old bank w t region (every region hp)⟩

end

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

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
local notation "Slo" => M × Icc lo hi
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε'

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section

/-- All comparisons are for the same dimension and manifold. The
endpoint, raw data and metric are specialized at the eventual election. -/
def TerminalKernelComparison : Prop :=
  ∀ {pos : 0<n} {Nmin : Fin 2 → ℕ} {lo hi : ℝ} {f : M → ReferenceAmbient n}
    (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)),
    100 ≤ n → (∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) →
    (∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) →
    NativeKernelGraphComparison (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) b «D» raw z m ρ sf θ d ds δ C code g

end

theorem from_terminal_of_comparison (compare : TerminalKernelComparison (n := n) (M := M)) (tail : 6400*(2048+1)≤n) (ord : lo≤hi) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ)
    (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ) (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (full : NativeTerminalFiber «D» seed r Nmin f₀ t b g old bank w region lo hi C) :
    NativeFourDirectionFiber «D» seed r Nmin f₀ t b g old bank w region lo hi C ord imm := by
  delta NativeTerminalFiber at full
  delta NativeFourDirectionFiber
  intro actual base
  have actualSmooth (i : «D».Inputs) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (actual i) :=
    (hf i).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) i)
  refine fourFiberKeepSites (old := old) (bank := bank) (region := region)
    (Patch := RetainedSite n («D».beforePulse+1) → Set M)
    (Mask := RetainedSite n («D».beforePulse+1) → M → ℝ) full ?_
  intro ρ sf θ sw prog K O d ds η sites code pick δ hδ J hJ hbase
  refine fourFiberKeepInteger (Z := NativeInteger n pos Nmin) (Choices := MasterChoices n)
    (pick δ hδ J hJ hbase) ?_
  intro z m pay
  have chosen := compare (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (f := f)
    b «D» actual z m ρ sf θ d ds δ C code g ((by decide : 100≤6400*(2048+1)).trans tail) imm actualSmooth
  exact elect_original_four_rotations_with_spray_of_comparison
    (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (f := f)
    (b := b) («D» := «D») (raw := actual) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (δ := δ) (C := C) (code := code) (seed := seed) (g := g)
    ord tail href imm actualSmooth prog.switch_smooth sites.layout.selector_smooth
    sites.layout.donor_smooth chosen pay base sw K O η sites

theorem exists_native_four_directions_of_comparison (compare : TerminalKernelComparison (n := n) (M := M)) (hn : originalFourThreshold≤n)
    (f : M → ReferenceAmbient n) (hf : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiF : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0<lo) (ord : lo≤hi) :
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f, ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ U c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
          NativeFourDirectionFiber «D» seed r Nmin f₀ t b g old bank w region lo hi C ord hiF := by
  intro hd
  have basic : nativeBasicRankThreshold≤n :=
    (le_max_left nativeBasicRankThreshold (6400*(2048+1))).trans hn
  have tail : 6400*(2048+1)≤n :=
    (le_max_right nativeBasicRankThreshold (6400*(2048+1))).trans hn
  obtain ⟨seed,r,hr,hpos,«D»,hD,C,hC,dist,selected⟩ :=
    exists_native_terminal (n := n) (M := M) basic f hf hiF g U hU Nmin lo hi hl
  refine ⟨seed,r,hr,hpos,«D»,hD,C,hC,dist,?_⟩
  refine fourFiberMapRegions (OldSet := Set (OldLine n → M → ℝ)) (BankSet := Set (Fin 2 → M → ℝ))
    (Numbers := CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (Jet := Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (Region := Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) selected ?_
  intro old bank w t region full
  exact from_terminal_of_comparison (compare := compare) (n := n) (M := M) (pos := hpos) (f := f) (lo := lo) (hi := hi)
    (b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd))
    («D» := «D») (seed := seed) (g := g) (C := C)
    tail ord hf hiF r Nmin (fun _ _ => 0) (fun _ => contMDiff_const) t old bank w region full

#print axioms fourFiberKeepSites
#print axioms fourFiberKeepInteger
#print axioms fourFiberMapRegions
#print axioms TerminalKernelComparison
#print axioms from_terminal_of_comparison
#print axioms exists_native_four_directions_of_comparison
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
