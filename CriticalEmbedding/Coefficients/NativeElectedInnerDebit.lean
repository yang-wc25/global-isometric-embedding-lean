import CriticalEmbedding.Coefficients.NativeCriticalGraphColumns
import CriticalEmbedding.Installation.H2SingleWitness
import CriticalEmbedding.Installation.H1FixedCoverTransport
import CriticalEmbedding.Coefficients.NativeElectedPulseMean
import CriticalEmbedding.Coefficients.OriginalPulsePacketElection
import CriticalEmbedding.Endpoint.NativePaymentValidity

/-! The ordinary donor amplitude is evaluated with its inner selector.
The optional mask and the solved phases keep the outer selector.
The reference pulse fields are the ones chosen before either graph. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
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
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open Installation.FiniteInstallationFamily
open CriticalEmbedding.Endpoint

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
      referencePulseEnergy (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) f weak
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
    ∃ limit > (0 : ℝ),∀ e∈Ioc 0 limit,∀ (χ : RetainedSite n («D».beforePulse+1) → M → ℝ),
      (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) → (∀ i,range (χ i)⊆Icc 0 1) →
      ∀ (R : OldLine n → M → ℝ) (o : Fin «D».beforePulse → ℝ) (p t s : ℝ),0<s →
      (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (R i)) →
      let H := electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code χ weight weak fields R o p t s
      H.Smooth (n := n) ∧ ∃ L > (0 : ℝ),∀ A : ℝ,Phase1.IsSmoothSymmetricTensor (H.family (n := n) A) ∧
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
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord
    (fun (i : OldLine n) (y : M×ℝ) => r i (Prod.fst y)) B)
  (q : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n) (pulse : M → Icc (0:ℝ) 1)

local notation "T₀" => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord radii B spray q pulse

theorem electedInnerDebit_mean (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn) :
    (T₀).RowSeparation H₀ ∧ (T₀).install H₀=H₀ ∧
      ∀ A x (u v : TangentSpace IM x),(T₀).meanValue H₀ A x u v=(H₀).family A x u v := by
  let tab := T₀
  let data := H₀
  have sep : tab.RowSeparation data := elected_integer_row_separation hn z hz tab data
    upperSiteLabel d (fundedReceiver «D».name) C (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))
  have outer : tab.install outer₀=outer₀ :=
    SliceCoordinates.electedSlowDebit_closed «D» raw z m ρ sf θ d ds ε δ C code seed ord radii B spray
      ratios rp rt strength (fun _ => 1) energy₀ q pulse
  have installed : tab.install data = data :=
    congrArg (fun H : SlowDebit.FourPartData (Fin «D».beforePulse) (OldLabel n) (Fin («D».beforePulse+1))
      (PublicMode n) (RetainedSite n («D».beforePulse+1)) M => {H with ordinaryWeight := left₀}) outer
  refine ⟨sep,installed,?_⟩
  intro A x u v
  exact (tab.family_apply_eq_meanValue data sep A x u v).symm.trans
    (congrArg (fun H : SlowDebit.FourPartData (Fin «D».beforePulse) (OldLabel n) (Fin («D».beforePulse+1))
      (PublicMode n) (RetainedSite n («D».beforePulse+1)) M => H.family A x u v) installed)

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
          H.Smooth (n := n) ∧ ∃ L > (0 : ℝ),∀ A : ℝ,Phase1.IsSmoothSymmetricTensor (H.family (n := n) A) ∧
            ∀ x v,|H.family A x v v|≤L*A^2*metric.inner x v v := by
  obtain ⟨χ,reg,nested,nerve⟩ := exists_inner_strength_selectors «D» raw base ρ sf θ sw K O d ds η sites
  have basic := NativeMainlineWindow.basic «D» raw z m ρ sf θ d ds b g lo₄ hi₄ δ C code main
  have hold := NativeBasicRankWindow.exact_held «D» raw z m ρ sf θ d ds b g lo₄ hi₄ δ C code basic
  obtain ⟨limit,hlim,works⟩ := reference_inner_debit_prices (b := b) (g := g)
    («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (δ := δ) (C := C) (code := code) weight weak fields metric href imm
    hf hflag sites.layout.selector_smooth sites.layout.selector_range sites.layout.donor_smooth hold
  refine ⟨χ,reg,nested,nerve,?_⟩
  intro upper hu
  obtain ⟨e,he,geometry,fields₄⟩ := elect_joint_pulse_rotations b «D» raw z m ρ sf θ d ds δ C code seed g
    imm weight rad base sw K O η sites main mixed rot (min upper limit) (lt_min hu hlim)
  refine ⟨e,⟨he.1,he.2.trans_le (min_le_left _ _)⟩,geometry,fields₄,?_⟩
  exact works e ⟨he.1,he.2.le.trans (min_le_right _ _)⟩ χ (fun j => (reg j).1) (fun j => (reg j).2)

#print axioms electedInnerDebit
#print axioms electedInnerDebit_pulse
#print axioms electedInnerDebit_smooth
#print axioms elect_inner_priced_pulse
#print axioms reference_inner_debit_prices
#print axioms electedInnerDebit_mean

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Function Set Manifold Topology Bundle GlobalEmbedding.Paper CriticalEmbedding.Reference
  Installation Installation.FiniteInstallationFamily Stress
open scoped ContDiff Topology InnerProductSpace Classical
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Amb" => ReferenceAmbient n
local notation:max "Nrm" F:arg x:arg => normalSpace (I := IM) F x

def referenceDerivativeBound (g : Draft.Metric n M) (f P : M → Amb) (a : ℝ) : Prop :=
  ∀ x (v : TangentSpace IM x),
    ‖mvfderiv IM P x v-mvfderiv IM f x v‖^2≤a^2*g.inner x v v

/-- The coefficient reference remains fixed while the debit, amplitude
and final Gram accuracy vary. The reference and the responding placement
are compared to the same C¹ map. -/
def HandlesHorizontalDebits (g : Draft.Metric n M) (f P : M → Amb) : Prop :=
  ∀ K : ℝ,0≤K → ∃ A₀ C : ℝ,0<A₀ ∧ 0<C ∧
    ∀ H : ℝ → Phase1.CovariantTwoTensorField n M,∀ A : ℝ,0<A → A<A₀ → K*A^2<1 →
      Phase1.IsSmoothSymmetricTensor (H A) → (∀ x v,|H A x v v|≤K*A^2*g.inner x v v) →
      ∀ η : ℝ,0<η → ∃ u : M → Amb,
        ContMDiff IM 𝓘(ℝ,Amb) ∞ u ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x)) ∧
        (∀ x (v : TangentSpace IM x),v≠0 →
          let error := g.inner x v v-H A x v v-inducedMetric (I := IM) u x v v
          0<error ∧ error<η*g.inner x v v) ∧
        (∀ x,‖u x-f x‖≤C*A) ∧ referenceDerivativeBound g f u (C*A) ∧
        (∀ x,‖(Nrm u x).starProjection-(Nrm P x).starProjection‖≤1/2) ∧ ProjectionDoor (n := n) P u

#print axioms referenceDerivativeBound
#print axioms HandlesHorizontalDebits
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Function Set Manifold Topology Bundle GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
  CriticalEmbedding.Reference Installation Installation.FiniteInstallationFamily
open scoped ContDiff Topology InnerProductSpace Classical

private theorem graphDebitTensor {base reserve horizontal vertical total : ℝ}
    (bal : reserve = base - vertical) (decomp : total = horizontal + vertical) :
    base - total = reserve - horizontal := by
  linarith only [bal, decomp]

private theorem graphDebitOrder {base metric debit bound total : ℝ}
    (balance : total = base - metric)
    (h : 0 < base - debit - metric ∧ base - debit - metric < bound) :
    0 < total - debit ∧ total - debit < bound := by
  have equal : total - debit = base - debit - metric := by linarith only [balance]
  exact equal.symm ▸ h

private theorem graphDebitCap {K A : ℝ} (hK : 0 ≤ 2*K) (ha : 0 < A)
    (h : A < min 1 (1/(2*K+1))) : (2*K)*A^2 < 1 := by
  have small : A < 1 := h.trans_le (min_le_left _ _)
  have ratio : A < 1/(2*K+1) := h.trans_le (min_le_right _ _)
  have den : 0 < 2*K+1 := add_pos_of_nonneg_of_pos hK zero_lt_one
  have square : A^2 ≤ A := by
    simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left small.le ha.le
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left square hK)
  have atOne := (lt_div_iff₀ den).mp ratio
  linarith only [atOne,ha]

private theorem graphDebitPrice {K base reserve cost : ℝ} (A : ℝ) (hK : 0 ≤ K)
    (half : (1/2 : ℝ)*base ≤ reserve) (h : cost ≤ K*A^2*base) :
    cost ≤ (2*K)*A^2*reserve := by
  calc
    _ ≤ K*A^2*base := h
    _ ≤ K*A^2*(2*reserve) := mul_le_mul_of_nonneg_left (by linarith only [half])
      (mul_nonneg hK (sq_nonneg A))
    _ = _ := by ring

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {pos : 0<n}
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Amb" => ReferenceAmbient n
local notation "Q" => ((n-2)*(n-1)/2)
local notation:max "Nrm" F:arg x:arg => normalSpace (I := IM) F x

section Transport
variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) (P u : M → ReferenceAmbient n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
  (s : ℝ) (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (inj : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x)) (door : ProjectionDoor (n := n) P u)
  (h₇ : 7≤n)
local notation "Paid" => CriticalEmbedding.E («D».beforePulse+1)
local notation "graph₀" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)

/-- The same-reference polar already present in the installed graph
split has an explicit inverse. Conjugating by it makes the second
summand exactly the polar from the elected reference to the H2 map. -/
private def respondingHorizontalChange (x : M) : Nrm P x ≃ₗᵢ[ℝ] Nrm u x :=
  (actualNormalPolarEquiv (Nrm u x) (Nrm P x) (door x)).trans
    (actualNormalPolarEquiv (Nrm u x) (Nrm u x) (same_horizontal_door (n := n) u x)).symm

private theorem horizontalChange_read (x : M) (w : Nrm P x) :
    horizontalPolarReader (n := n) (d := 2*n-1) u u (same_horizontal_door (n := n) u) x (respondingHorizontalChange P u door x w)=
      horizontalPolarReader (n := n) (d := 2*n-1) P u door x w := by
  let J := actualNormalPolarEquiv (Nrm u x) (Nrm u x) (same_horizontal_door (n := n) u x)
  let B := actualNormalPolarEquiv (Nrm u x) (Nrm P x) (door x)
  exact J.apply_symm_apply (B w)

def respondingGraphSplit (x : M) : WithLp 2 (Paid × Nrm P x) ≃ₗᵢ[ℝ] Nrm graph₀ x :=
  (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ Paid)
    (respondingHorizontalChange P u door x)).trans
    (criticalNormalSplit «D» u height s smooth hh inj h₇ x)

theorem respondingGraphSplit_read (x : M) (z : Paid) (w : Nrm P x) :
    ((respondingGraphSplit «D» P u height s smooth hh inj door h₇ x (WithLp.toLp 2 (z,w)) : Nrm graph₀ x) :
      CriticalEmbedding.E (criticalDim n)) = inventoryGraphCoordinates «D» h₇
        (graphVerticalReader (actualGraphSlope (n := n) (d := 2*n-1) (m := «D».beforePulse) u (inventoryHeight «D» height) s inj x) z +
          graphHorizontalReader («D».beforePulse+1) (horizontalPolarReader (n := n) (d := 2*n-1) P u door x) w) := by
  have read := criticalNormalSplit_read (n := n) (M := M) (pos := pos)
    «D» u height s smooth hh inj h₇ x z (respondingHorizontalChange P u door x w)
  exact read.trans (congrArg (fun v : Nrm u x =>
    inventoryGraphCoordinates «D» h₇
      (graphVerticalReader (actualGraphSlope (n := n) (d := 2*n-1) (m := «D».beforePulse)
        u (inventoryHeight «D» height) s inj x) z +
       Reference.graphLeft (2*n-1) («D».beforePulse+1) (v : Amb)))
    (horizontalChange_read (n := n) (M := M) P u door x w))
end Transport

section Debit
variable (g₀ g : Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height) (spos : 0<s) (binj : Injective height)
  (exactReserve : ∀ x v w,g₀.inner x v w = g.inner x v w-s^2*inducedMetric (I := 𝓘(ℝ,CriticalEmbedding.E n)) height x v w)
  (dist : M → M → ℝ) (cb db : ℝ) (heightFloor : Draft.heightMargins (fun x => s • height x) dist cb db)

include hh exactReserve in
private theorem graph_original_tensor (u : M → Amb) (hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u)
    (x : M) (v w : TangentSpace IM x) :
    let F := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
    g.inner x v w-inducedMetric (I := IM) F x v w =
      g₀.inner x v w-inducedMetric (I := IM) u x v w := by
  intro F
  have sm := contMDiff_referenceGraph hu hh s
  have moved := inducedMetric_linear_isometry (x := x)
    (criticalGraphCoordinates n h₇).toLinearIsometry (sm.mdifferentiableAt (by simp)) v w
  have decomp := inducedMetric_referenceGraph (x := x) (hu.mdifferentiableAt (by simp))
    (hh.mdifferentiableAt (by simp)) s v w
  exact graphDebitTensor (exactReserve x v w) (moved.trans decomp)

/-- For a responding horizontal map, assemble the actual critical graph
in the same height block for which the reserve was paid. -/
def RespondingGraph (f P : M → Amb) (H : ℝ → Phase1.CovariantTwoTensorField n M) (A η price : ℝ) : Prop :=
  ∃ u : M → Amb, ∃ hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u,
    ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x), ∃ door : ProjectionDoor (n := n) P u,
    let F := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
    (∀ x,‖u x-f x‖≤price*A) ∧ referenceDerivativeBound g₀ f u (price*A) ∧
    (∀ x,‖(Nrm u x).starProjection-(Nrm P x).starProjection‖≤1/2) ∧
    ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F ∧ IsClosedEmbedding F ∧
    (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) F x)) ∧
    Draft.heightMargins (criticalHeightReadout n h₇ ∘ F) dist cb db ∧ Draft.heightMargins F dist cb db ∧
    (∀ x v w,g.inner x v w-inducedMetric (I := IM) F x v w=g₀.inner x v w-inducedMetric (I := IM) u x v w) ∧
    (∀ x (v : TangentSpace IM x),v≠0 →
      let error := g.inner x v v-inducedMetric (I := IM) F x v v-H A x v v
      0<error ∧ error<η*g₀.inner x v v) ∧
    ∀ {pos : 0<n} («D» : NativeInventory IM M n pos) (x : M),
      ∃ e : WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm P x) ≃ₗᵢ[ℝ] Nrm F x,
      ∀ z w,(e (WithLp.toLp 2 (z,w))).val = inventoryGraphCoordinates «D» h₇
        (graphVerticalReader (actualGraphSlope (n := n) (d := 2*n-1) (m := «D».beforePulse) u (inventoryHeight «D» height) s inj x) z +
          graphHorizontalReader («D».beforePulse+1) (horizontalPolarReader (n := n) (d := 2*n-1) P u door x) w)

include hh spos binj exactReserve heightFloor in
theorem responding_graphs_for_debits (f P : M → Amb) (buy : HandlesHorizontalDebits g₀ f P)
    (K : ℝ) (nonneg : 0≤K) :
    ∃ A₀ C : ℝ,0<A₀ ∧ 0<C ∧
      ∀ H : ℝ → Phase1.CovariantTwoTensorField n M,∀ A : ℝ,0<A → A<A₀ → K*A^2<1 →
        Phase1.IsSmoothSymmetricTensor (H A) → (∀ x v,|H A x v v| ≤ K*A^2*g₀.inner x v v) →
        ∀ η : ℝ,0<η → RespondingGraph g₀ g h₇ height s dist cb db f P H A η C := by
  obtain ⟨A₀,C,pos,cpos,respond⟩ := buy K nonneg
  refine ⟨A₀,C,pos,cpos,?_⟩
  intro H A hA lA scaled smoothH priceH η hη
  obtain ⟨u,hu,inj,err,hpos,first,pgap,door⟩ := respond H A hA lA scaled smoothH priceH η hη
  let G := referenceGraph u height s
  let J := criticalGraphCoordinates n h₇
  let F := J ∘ G
  have smoothG := contMDiff_referenceGraph hu hh s
  have closedG := isClosedEmbedding_referenceGraph hu hh binj spos.ne'
  have smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F :=
    J.toLinearIsometry.toContinuousLinearMap.contMDiff.comp smoothG
  have readout : criticalHeightReadout n h₇ ∘ F = (fun x => s • height x) :=
    funext (criticalHeightReadout_graph h₇ u height s)
  have margin : Draft.heightMargins (criticalHeightReadout n h₇ ∘ F) dist cb db :=
    (congrArg (fun H : M → CriticalEmbedding.E Q => Draft.heightMargins H dist cb db) readout).mpr heightFloor
  have tensor := graph_original_tensor g₀ g h₇ height s hh exactReserve u hu
  refine ⟨u,hu,inj,door,hpos,first,pgap,smooth,smooth.continuous.isClosedEmbedding
    (J.injective.comp closedG.injective),?_,margin,heightMargins_of_linear_projection (F := F)
    (criticalHeightReadout n h₇) (criticalHeightReadout_norm_le n h₇) margin,tensor,?_,?_⟩
  · intro x
    exact injective_mfderiv_linear_isometry J.toLinearIsometry (smoothG.mdifferentiableAt (by simp))
      (injective_mfderiv_referenceGraph (hu.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp)) (inj x) s)
  · intro x v hv
    exact graphDebitOrder (tensor x v v) (err x v hv)
  · intro _ «D» x
    exact ⟨respondingGraphSplit «D» P u height s hu hh inj door h₇ x,
      respondingGraphSplit_read «D» P u height s hu hh inj door h₇ x⟩

end Debit


/-- A price measured in the original metric can be used directly. The
absolute amplitude threshold absorbs both the conversion to the
reserved metric and the strict positivity required in H2. -/
def OriginalMetricGraphResponse (g₀ g : Draft.Metric n M) (h₇ : 7≤n)
    (height : M → CriticalEmbedding.E Q) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (f P : M → Amb) : Prop :=
  ∀ K : ℝ,0≤K → ∃ A₀ C : ℝ,0<A₀ ∧ 0<C ∧
    ∀ H : ℝ → Phase1.CovariantTwoTensorField n M,∀ A : ℝ,0<A → A<A₀ →
      Phase1.IsSmoothSymmetricTensor (H A) → (∀ x v,|H A x v v| ≤ K*A^2*g.inner x v v) →
      ∀ η : ℝ,0<η → RespondingGraph g₀ g h₇ height s dist cb db f P H A η C

theorem original_metric_graph_response (g₀ g : Draft.Metric n M) (h₇ : 7≤n)
    (height : M → CriticalEmbedding.E Q) (s : ℝ)
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height) (spos : 0<s) (binj : Injective height)
    (reserve : ∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I := IM) height x v w)
    (half : ∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v)
    (dist : M → M → ℝ) (cb db : ℝ) (margin : Draft.heightMargins (fun x => s • height x) dist cb db)
    (f P : M → Amb) (buy : HandlesHorizontalDebits g₀ f P) : OriginalMetricGraphResponse g₀ g h₇ height s dist cb db f P := by
  intro K hK
  have hK₂ : 0≤2*K := by positivity
  obtain ⟨a,C,ha,hC,resp⟩ := responding_graphs_for_debits g₀ g h₇ height s hh spos binj reserve
    dist cb db margin f P buy (2*K) hK₂
  let cap := 1/(2*K+1)
  have denom : 0<2*K+1 := add_pos_of_nonneg_of_pos hK₂ zero_lt_one
  have hc : 0<cap := one_div_pos.mpr denom
  refine ⟨min a (min 1 cap),C,lt_min ha (lt_min zero_lt_one hc),hC,?_⟩
  intro H A hA upper smooth price η hη
  have scaled := graphDebitCap hK₂ hA (upper.trans_le (min_le_right a (min 1 cap)))
  refine resp H A hA (upper.trans_le (min_le_left _ _)) scaled smooth ?_ η hη
  exact fun x v => graphDebitPrice A hK (half x v) (price x v)

section ReservedHeight
attribute [local instance 2000] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm

/-- Choose the separating height before the horizontal bundle. Every purchase
on that bundle gives a response for the same original metric and margins. -/
private theorem reserved_height_graph_response (h₇ : 7≤n) (g : Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I := IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ∀ f P : M → Amb, HandlesHorizontalDebits g₀ f P →
          OriginalMetricGraphResponse g₀ g h₇ height s dist cb db f P := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let dist := fun x y : M => (riemannianEDist IM x y).toReal
  obtain ⟨b₀,smooth,embed,injd⟩ := heightExists_of_compact (n := n) (M := M)
  let J := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1
  let height := J ∘ b₀
  have sm : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height := J.toContinuousLinearMap.contMDiff.comp smooth
  have hinj : Injective height := J.injective.comp embed.injective
  obtain ⟨s,hs,g₀,reserve,half⟩ := exists_reserved_height_metric g height sm
  obtain ⟨cb,db,hm⟩ := exists_scaled_vertical_heightMargins h₇ g b₀
    (smooth.of_le (by simp)) embed.injective injd hs
  have readHeight : (fun x => s • height x) = (fun x => J (s • b₀ x)) :=
    funext fun x => (map_smul J s (b₀ x)).symm
  have margin : Draft.heightMargins (fun x => s • height x) dist cb db :=
    (congrArg (fun H : M → CriticalEmbedding.E Q => Draft.heightMargins H dist cb db) readHeight).mpr hm
  refine ⟨b₀,smooth,embed,s,hs,g₀,cb,db,reserve,half,margin,?_⟩
  intro f P buy
  exact original_metric_graph_response g₀ g h₇ height s sm hs hinj
    reserve half dist cb db margin f P buy

end ReservedHeight

#print axioms graph_original_tensor
#print axioms respondingHorizontalChange
#print axioms horizontalChange_read
#print axioms graphDebitTensor
#print axioms graphDebitOrder
#print axioms graphDebitCap
#print axioms graphDebitPrice
#print axioms respondingGraphSplit_read
#print axioms responding_graphs_for_debits
#print axioms respondingGraphSplit
#print axioms RespondingGraph
#print axioms OriginalMetricGraphResponse
#print axioms original_metric_graph_response
#print axioms reserved_height_graph_response

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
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

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:max q:max y:max i:max => materialSpray (n := n) (M := M) (lo := lowerₚ) (hi := upperₚ) (f := f) radius₁ B (materialRawDecode (n := n) q) y i

open Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n)
  (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation:max "Hdebit" e:max ratios:max p:max t:max cost:max =>
  electedInnerDebit (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
    «D» raw z m ρ sf θ d ds e δ C χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation:max "Tread" B:max spray:max q:max pulse:max =>
  SliceCoordinates.electedFourierTable (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code)
    «D» raw z m ρ sf θ d ds ε δ C seed orderₚ radius₁ B spray (materialRawDecode (n := n) q) pulse

/-- The uniform slow price and responding graph do not depend on the
chosen physical rotation. At every accepted amplitude the degree of
accuracy of the original metric is still freely prescribable. -/
def GraphDebitPrices : Prop :=
  ∀ (ratios : Fin «D».beforePulse → ℝ) (p t cost : ℝ),0<cost →
    let H := Hdebit ε ratios p t cost
    H.Smooth (n := n) ∧ ∃ K A₀ price : ℝ,0<K ∧ 0<A₀ ∧ 0<price ∧
      (∀ A : ℝ,Phase1.IsSmoothSymmetricTensor (H.family (n := n) A) ∧
        ∀ x v,|H.family A x v v|≤K*A^2*g.inner x v v) ∧
      ∀ A∈Ioo 0 A₀,∀ η : ℝ,0<η →
        RespondingGraph g₀ g h₇ height s dist cb db lim f (H.family (n := n)) A η price

/-- This is the field chosen for the true pulse. All phases and the
mean use its old and public rows and the same chosen vector of
coefficients, including at later realized pulse times. -/
def RotatedOriginalMean (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε,
    ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr), IsOpen V ∧
      (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
      (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (f := f) (lo := lowerₚ) (hi := upperₚ) (code := code) «D» raw z m ρ sf θ d ds δ C ε
          y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ spray : _root_.CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.NativePhysicalSprayAt
        (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds ε δ C orderₚ radius₁ B,
        ∀ (extra : Parameter → Prop), (∀ᵐ q : Parameter, extra q) →
          ∀ Vᵣ : Set Parameter, IsOpen Vᵣ → 0∈Vᵣ → ∃ q∈Vᵣ, extra q ∧
            OriginalFourRotation (n := n) (M := M) (pos := pos) (Nmin := Nmin)
              (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z m ρ sf θ d ds δ C ε orderₚ radius₁ B imm q ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B q y i)=1) ∧
            ∀ (ratios : Fin «D».beforePulse → ℝ) (p t cost : ℝ) (pulse : M → Time),
              let H := Hdebit ε ratios p t cost
              let T := Tread B spray q pulse
              T.RowSeparation H ∧ T.install H=H ∧
              ∀ A x (v w : TangentSpace IM x),T.meanValue H A x v w=H.family A x v w

private theorem selected_rotated_mean (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (selected : PhysicalFourDirectionAt b «D» raw z m ρ sf θ d ds ε δ C code seed imm) :
    RotatedOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,compare,spray,rotations⟩ := selected
  refine ⟨E,V,B,opened,slab,smooth,norm,compare,spray,?_⟩
  intro extra ae U hU zero
  obtain ⟨q,hq,prop,rot,energy⟩ := rotations extra ae U hU zero
  refine ⟨q,hq,prop,rot,?_,?_⟩
  · intro y i
    exact (true_pair_energy (accel B q y i)).symm.trans (energy y i)
  · intro ratios p t cost pulse
    exact electedInnerDebit_mean (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code)
      «D» raw z m ρ sf θ d ds ε δ C seed χ weight weak fields
      (fun _ _ => 1) ratios p t cost orderₚ B spray (materialRawDecode (n := n) q) pulse hn hz

/-- The prices are paid on the original raw, with the original
metric. One coupling lies in both paid windows. -/
theorem elected_candidate_graph_response (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (hflag : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf j))
    (respond : OriginalMetricGraphResponse g₀ g h₇ height s dist cb db lim f)
    (rad : ℝ) (base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (floor : ℝ)
    (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds floor)
    (reg : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (main : NativeMainlineWindow (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C)
    (mixed : TerminalMixedWindow (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
      (code := code) «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C seed rad)
    (rot : OriginalFourDirectionWindow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z m ρ sf θ d ds δ C seed orderₚ imm)
    (upper : ℝ) (positive : 0<upper) :
    ∃ e∈Ioo 0 upper,ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds e δ C code b g weight rad ∧
      RotatedOriginalMean b «D» raw z m ρ sf θ d ds e δ C code seed χ weight weak fields imm ∧
      GraphDebitPrices «D» raw z m ρ sf θ d ds e δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields := by
  have basic := NativeMainlineWindow.basic (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code main
  have held := NativeBasicRankWindow.exact_held (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code basic
  obtain ⟨cap,capPos,buy⟩ := reference_inner_debit_prices
    (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (b := b) («D» := «D») (raw := raw) (z := z)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code) (g := g)
    weight weak fields g href imm hf hflag sites.layout.selector_smooth sites.layout.selector_range
    sites.layout.donor_smooth held
  obtain ⟨e,he,geom,selected⟩ := elect_joint_pulse_rotations
    (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
    b «D» raw z m ρ sf θ d ds δ C seed g imm weight rad base sw K O floor sites main mixed rot
    (min upper cap) (lt_min positive capPos)
  have heCap : e ∈ Ioc 0 cap := ⟨he.1,he.2.le.trans (min_le_right _ _)⟩
  have priced := buy e heCap χ (fun j => (reg j).1) (fun j => (reg j).2)
  refine ⟨e,⟨he.1,he.2.trans_le (min_le_left _ _)⟩,geom,
    selected_rotated_mean b «D» raw z m ρ sf θ d ds e δ C code seed χ weight weak fields imm hn hz selected,?_⟩
  intro ratios p t cost hcost H
  obtain ⟨hH,L,hL,smoothAndPrice⟩ :=
    priced (fun _ _ => 1) ratios p t cost hcost (fun _ => contMDiff_const)
  obtain ⟨a,c,ha,hc,placement⟩ := respond L hL.le
  refine ⟨hH,L,a,c,hL,ha,hc,smoothAndPrice,?_⟩
  intro A hA
  exact placement (H.family (n := n)) A hA.1 hA.2 (smoothAndPrice A).1 (smoothAndPrice A).2

def NamedRespondingFiber (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb)
    (fields : ReferencePulseFields (f := f) weight weak)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E Q)
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := IM) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := IM) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := IM) (rewrittenList pos «D».name raw ρ θ base) «D».name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms «D».name K d ds ∧
    ∃ χ : Site → M → ℝ,
      (∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1) ∧
      (∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1}) ∧
      (∀ J : Finset Site,(⋂ i∈J,tsupport (χ i))=∅ ↔ (⋂ i∈J,tsupport (d i))=∅) ∧
    ∃ code ∈ region,
      DetectsScalarRows IM (rewrittenList pos «D».name raw ρ θ base) (fundedReceiver «D».name) (Fin.last «D».beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
            (code := code) «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C z m ∧
          NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ∧
          TerminalMixedWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r ∧
          OriginalFourDirectionWindow b «D» raw z m ρ sf θ d ds δ C code seed orderₚ imm ∧
          (∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            RotatedOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm ∧
            GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held

theorem named_responding_fiber (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (respond : OriginalMetricGraphResponse g₀ g h₇ height s dist cb db lim f)
    (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ) (h₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (full : FourDirectionPulseFiber «D» seed r Nmin f₀ t b g old bank w region C weight imm) :
    NamedRespondingFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim imm := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,memCode,detect,choices⟩ := full
  delta NamedRespondingFiber
  intro raw base
  obtain ⟨χ,reg,inside,nerve⟩ := _root_.CriticalEmbedding.Endpoint.exists_inner_strength_selectors
    (n := n) (M := M) (pos := pos) «D» raw base ρ sf θ sw K O d ds η sites
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,χ,reg,inside,nerve,
    code,memCode,detect,?_⟩
  intro δ hδ J opened mem
  obtain ⟨z,m,insideJ,cand,main,mixed,rot,_,initial,prefixPass⟩ := choices δ hδ J opened mem
  obtain ⟨hn,hz⟩ := cand.2.2.2.2.2
  have smoothRaw (j : «D».Inputs) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j) :=
    (h₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  refine ⟨z,m,insideJ,cand,main,mixed,rot,?_,initial,prefixPass⟩
  exact elected_candidate_graph_response (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
    (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (δ := δ) (C := C) (code := code) (seed := seed) (g := g)
    (g₀ := g₀) (h₇ := h₇) (height := height) (s := s) (dist := dist) (cb := cb) (db := db)
    (lim := lim) (χ := χ) (weight := weight) (weak := weak) (fields := fields)
    imm href smoothRaw prog.switch_smooth respond r base sw K O η sites reg hn hz main mixed rot

def RespondingMaterialData (f : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (g : Reference.Draft.Metric n M) (U : M → Set M) (Nmin : Fin 2 → ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E Q)
    (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim : M → Amb) : Prop :=
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),∃ fields : ReferencePulseFields (f := f) weight weak,
    ∃ r : ℝ, 0<r ∧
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
          NamedRespondingFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields g₀ h₇ height s dist cb db lim imm

theorem FourDirectionPulseData.responding_material {P : M → Amb} {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x)}
    (smooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ P) {U : M → Set M} {Nmin : Fin 2 → ℕ}
    («given» : FourDirectionPulseData P imm g U Nmin) (respond : OriginalMetricGraphResponse g₀ g h₇ height s dist cb db lim P) :
    RespondingMaterialData P imm g U Nmin g₀ h₇ height s dist cb db lim := by
  delta RespondingMaterialData
  intro hd
  obtain ⟨seed,weight,weak,fields,r,hr,hpos,«D»,hD,C,minors,distance,old,ho,bank,hb,lib,w,t,initial,basic,every⟩ := «given»
  refine ⟨seed,weight,weak,fields,r,hr,hpos,«D»,hD,C,minors,distance,old,ho,bank,hb,lib,w,t,initial,basic,?_⟩
  intro region hreg
  exact named_responding_fiber (n := n) (M := M) (pos := hpos) (f := P)
    (b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd))
    («D» := «D») (C := C) (seed := seed) (g := g) (g₀ := g₀)
    (h₇ := h₇) (height := height) (s := s) (dist := dist) (cb := cb) (db := db) (lim := lim)
    (weight := weight) (weak := weak) (fields := fields)
    imm smooth respond r Nmin (fun _ _ => 0) (fun _ => contMDiff_const) t old bank w region (every region hreg)

#print axioms GraphDebitPrices
#print axioms RotatedOriginalMean
#print axioms selected_rotated_mean
#print axioms elected_candidate_graph_response
#print axioms NamedRespondingFiber
#print axioms named_responding_fiber
#print axioms RespondingMaterialData
#print axioms FourDirectionPulseData.responding_material
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
