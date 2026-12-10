import CriticalEmbedding.Coefficients.NativeElectedPulseMean
import CriticalEmbedding.Coefficients.NativeFourDirectionPulsePacket
import CriticalEmbedding.Coefficients.Continuation.PreselectedSiteCutoffs
import CriticalEmbedding.Coefficients.PhysicalDonorStrength

/-! The ordinary donor amplitude is evaluated with its inner selector.
The optional mask and the solved phases keep the outer selector.
The reference pulse fields are the ones chosen before either graph. -/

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
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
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
open Installation.FiniteInstallationFamily

local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
  (r : OldLine n → M → ℝ) (ratios : Fin «D».beforePulse → ℝ) (rp rt strength : ℝ)

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "energy₀" => materialReferencePulseEnergy «D» raw z m ρ θ ds ε weight weak fields strength
local notation "outer₀" => materialEnergyDebit «D» raw z m ρ sf θ d ds ε δ C code r ratios rp rt strength
  (fun _ => 1) energy₀
local notation "left₀" => (fun i : Fin «D».beforePulse => physicalDonorWeight σ target₀ strength (Fin.castSucc i))

/-- The debit of the installed inner donor recipe, with independent
prescribed material energies at all residual labels. -/
def electedInnerDebit :
    SlowDebit.FourPartData (Fin «D».beforePulse) (OldLabel n) (Fin («D».beforePulse+1))
      (PublicMode n) (RetainedSite n («D».beforePulse+1)) M :=
  {outer₀ with ordinaryWeight := left₀}

local notation "H₀" => electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields r ratios rp rt strength
local notation "radii" => (fun (i : OldLine n) (y : M×ℝ) => r i (Prod.fst y))

/-- The physical recipe's pulse averaging is insensitive to the donor
amplitude update. This is an identity of the actual normalized weak
vectors in the original split reference normal. -/
theorem electedInnerDebit_pulse (x : M) :
    (H₀).pulseEnergy x =
      referencePulseEnergy
        ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
          amplitude := fun i => physicalDonorWeight σ target₀ strength i.castSucc } :
          Recipe M «D».beforePulse 4) f weak
        (fun i y _ => fields.2.2.2.1 i y) x (2*Real.pi) := rfl

theorem electedInnerDebit_smooth (hs : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (σ i))
    (rangeσ : ∀ i,range (σ i)⊆Icc 0 1) (positive : 0<strength)
    (h : (outer₀).Smooth (n := n)) : (H₀).Smooth (n := n) := by
  exact ⟨fun i _ => physicalDonorWeight_smooth σ hs rangeσ target₀ positive i.castSucc,
    h.ordinaryPhase,h.pulseAmplitude,h.pulseEnergy,h.pulsePhase,h.residualMask,h.residualEnergy,
    h.residualPhase,h.cutoff,h.primaryU,h.primaryV⟩

/-- Price all later inner donor selectors on the same raw and coupling
window. Each tensor price is obtained before the choice of terminal
frequency and after fixing the inner material selector. -/
theorem reference_inner_debit_prices (metric : Reference.Draft.Metric n M)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf j))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (rangeSite : ∀ j,range (ds j)⊆Icc 0 1)
    (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (win : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b g lo₄ hi₄ δ C code) :
    ∃ limit > (0 : ℝ), ∀ e ∈ Ioc (0 : ℝ) limit,∀ (χ : RetainedSite n («D».beforePulse+1) → M → ℝ),
      (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) → (∀ i,range (χ i)⊆Icc 0 1) →
      ∀ (R : OldLine n → M → ℝ) (o : Fin «D».beforePulse → ℝ) (p t s : ℝ),0<s →
      (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (R i)) →
      let H := electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code χ weight weak fields R o p t s
      H.Smooth (n := n) ∧ ∃ L > (0 : ℝ), ∀ A : ℝ,Phase1.IsSmoothSymmetricTensor (H.family (n := n) A) ∧
        ∀ x v,|H.family A x v v|≤L*A^2*metric.inner x v v := by
  obtain ⟨_,_,limit,hL,works⟩ := reference_pulse_debit_prices
    (b := b) (g := g) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
    (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code)
    weight weak fields metric href imm hf hflag hsite rangeSite hinner win
  refine ⟨limit,hL,?_⟩
  intro e he χ hχ rangeχ R o p t s hs hR H
  have paid := (works e he R o p t s hs hR).2.1
  have smooth : H.Smooth (n := n) :=
    electedInnerDebit_smooth «D» raw z m ρ sf θ d ds e δ C code χ weight weak fields R o p t s hχ rangeχ hs paid
  exact ⟨smooth,H.amplitude_family metric smooth⟩

variable (ord : lo≤hi) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord
    (fun (i : OldLine n) (y : M×ℝ) => r i (Prod.fst y)) B)
  (q : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n) (pulse : M → Icc (0:ℝ) 1)

local notation "T₀" => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord radii B spray q pulse

theorem electedInnerDebit_mean (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) :
    (T₀).RowSeparation H₀ ∧ (T₀).install H₀=H₀ ∧
      ∀ A x (u v : TangentSpace IM x),(T₀).meanValue H₀ A x u v=(H₀).family A x u v := by
  have sep : (T₀).RowSeparation H₀ := elected_integer_row_separation hn z hz T₀ H₀
    upperSiteLabel d (fundedReceiver «D».name) C (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))
  have outer : (T₀).install outer₀=outer₀ :=
    SliceCoordinates.electedSlowDebit_closed «D» raw z m ρ sf θ d ds ε δ C code seed ord radii B spray
      ratios rp rt strength (fun _ => 1) energy₀ q pulse
  have installed : (T₀).install H₀=H₀ :=
    congrArg (fun H : SlowDebit.FourPartData (Fin «D».beforePulse) (OldLabel n) (Fin («D».beforePulse+1))
      (PublicMode n) (RetainedSite n («D».beforePulse+1)) M => {H with ordinaryWeight := left₀}) outer
  refine ⟨sep,installed,?_⟩
  intro A x u v
  rw [←(T₀).family_apply_eq_meanValue H₀ sep,installed]

private local instance (j : ℕ) : Fintype (RetainedPlanePoint j) := Fintype.ofFinite _
private local instance (j : ℕ) (hj : 0<j) : Fintype (RetainedFlag (RetainedPlanePoint j) (oldRetainedLines j hj)) :=
  Fintype.ofFinite _

/-- The nested plateau and its finite intersection pattern are obtained
from the very sites of the rotation election. The coupling is then
chosen once in both the geometric and pricing windows. -/
theorem elect_inner_priced_pulse (metric : Reference.Draft.Metric n M)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf j))
    (rad : ℝ) (base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (sw : Fin 2 → M → ℝ) (K O : RetainedSite n («D».beforePulse+1) → Set M) (η : ℝ)
    (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η)
    (main : NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lo₄ hi₄ δ C code)
    (mixed : TerminalMixedWindow «D» raw z m ρ sf θ d ds b g lo₄ hi₄ δ C code seed rad)
    (rot : OriginalFourDirectionWindow b «D» raw z m ρ sf θ d ds δ C code seed (materialPulseInterval 4).2.1.le imm) :
    ∃ χ : RetainedSite n («D».beforePulse+1) → M → ℝ,
      (∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1) ∧
      (∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1}) ∧
      (∀ J : Finset (RetainedSite n («D».beforePulse+1)),(⋂ i∈J,tsupport (χ i))=∅ ↔ (⋂ i∈J,tsupport (d i))=∅) ∧
      ∀ upper > (0 : ℝ), ∃ e ∈ Ioo (0 : ℝ) upper,
        ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds e δ C code b g weight rad ∧
        PhysicalFourDirectionAt b «D» raw z m ρ sf θ d ds e δ C code seed imm ∧
        ∀ (R : OldLine n → M → ℝ) (o : Fin «D».beforePulse → ℝ) (p t s : ℝ),0<s →
          (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (R i)) →
          let H := electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code χ weight weak fields R o p t s
          H.Smooth (n := n) ∧ ∃ L > (0 : ℝ), ∀ A : ℝ,Phase1.IsSmoothSymmetricTensor (H.family (n := n) A) ∧
            ∀ x v,|H.family A x v v|≤L*A^2*metric.inner x v v := by
  obtain ⟨menu,_,menuReg,pick⟩ := existsPreselectedIncidenceSiteCutoffs
    («D» := RetainedSite n («D».beforePulse+1)) (M := M) IM
  obtain ⟨V,χ,hm,openV,_,plate,inc⟩ := pick (fun j => tsupport (d j))
    (fun j => interior {x | ds j x = 1})
    (fun j => ⟨(isClosed_tsupport _).isCompact,isOpen_interior,sites.layout.selector_plateau j⟩)
  have reg (j) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1 :=
    ⟨(menuReg χ hm j).1,(menuReg χ hm j).2.1⟩
  have nested (j) : tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1} :=
    ⟨(plate j).1,(plate j).2.1.trans (subset_closure.trans (openV j).2.2.1)⟩
  have basic := NativeMainlineWindow.basic «D» raw z m ρ sf θ d ds b g lo₄ hi₄ δ C code main
  have hold := NativeBasicRankWindow.exact_held «D» raw z m ρ sf θ d ds b g lo₄ hi₄ δ C code basic
  obtain ⟨limit,hlim,works⟩ := reference_inner_debit_prices (b := b) (g := g)
    («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (δ := δ) (C := C) (code := code) weight weak fields metric href imm
    hf hflag sites.layout.selector_smooth sites.layout.selector_range sites.layout.donor_smooth hold
  refine ⟨χ,reg,nested,inc,?_⟩
  intro upper hu
  obtain ⟨e,he,geometry,fields₄⟩ := elect_joint_pulse_rotations b «D» raw z m ρ sf θ d ds δ C code seed g
    imm weight rad base sw K O η sites main mixed rot (min upper limit) (lt_min hu hlim)
  refine ⟨e,⟨he.1,he.2.trans_le (min_le_left _ _)⟩,geometry,fields₄,?_⟩
  exact works e ⟨he.1,he.2.le.trans (min_le_right _ _)⟩ χ (fun j => (reg j).1) (fun j => (reg j).2)

#print axioms elect_inner_priced_pulse
#print axioms reference_inner_debit_prices
#print axioms electedInnerDebit_mean

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
