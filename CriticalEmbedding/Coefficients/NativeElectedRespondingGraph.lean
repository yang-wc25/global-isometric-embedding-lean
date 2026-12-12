import CriticalEmbedding.Coefficients.NativeRespondingGraphNormal
import CriticalEmbedding.Coefficients.NativeElectedInnerDebit

/-! One raw material parameter, the original finite menus and a single
integer and rotation feed the H2 response. The inner switches are
chosen before the integer neighborhood. The price is independent of the
rotation, the pulse reading, the amplitude and its final accuracy. -/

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

open CriticalEmbedding.Reference Topology
attribute [local instance 2000] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm

theorem elected_graphs_for_original_metric (hn : originalFourThreshold≤n) (g : Draft.Metric n M)
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans ((le_max_right _ _).trans hn)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ IsEmbedding b₀ ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I := IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
          ∃ (P : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ P ∧
          ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x),
            (∀ x,‖P x-f x‖≤a) ∧ referenceDerivativeBound g₀ f P a ∧
            RespondingMaterialData P inj g U Nmin g₀ h₇ height s dist cb db f := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,bsm,bemb,s,spos,g₀,cb,db,exactReserve,half,margin,purchase⟩ :=
    height_and_responding_four_directions hn g U hU Nmin
  refine ⟨b₀,bsm,bemb,s,spos,g₀,cb,db,exactReserve,half,margin,?_⟩
  intro f exactGram contract
  obtain ⟨P,a,pa,upper,smooth,inj,close,diff,program,respond⟩ := purchase f exactGram contract
  refine ⟨P,a,pa,upper,smooth,inj,close,diff,?_⟩
  exact FourDirectionPulseData.responding_material
    (n := n) (M := M) (P := P) (imm := inj) (g := g) (g₀ := g₀) (h₇ := h₇)
    (height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀)
    (s := s) (dist := fun x y : M => (riemannianEDist IM x y).toReal)
    (cb := cb) (db := db) (lim := f) (U := U) (Nmin := Nmin) smooth program respond

#print axioms GraphDebitPrices
#print axioms RotatedOriginalMean
#print axioms selected_rotated_mean
#print axioms elected_candidate_graph_response
#print axioms NamedRespondingFiber
#print axioms named_responding_fiber
#print axioms RespondingMaterialData
#print axioms FourDirectionPulseData.responding_material
#print axioms elected_graphs_for_original_metric
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
