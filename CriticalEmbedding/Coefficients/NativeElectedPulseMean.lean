import CriticalEmbedding.Coefficients.NativeElectedSliceRegularity
import CriticalEmbedding.Coefficients.NativeElectedDebitAmplitude
import CriticalEmbedding.Coefficients.OriginalPulsePacketElection

/-! The old pulse enters the terminal Fourier table in two ways.  Its
reference angular mean determines the slow tensor before the height graph
is chosen. Its angular acceleration at the actual scale supplies the slice
of the terminal four-column family after the ordinary stages. -/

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
open Installation.FiniteInstallationFamily

local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

@[simp] theorem sprayPulse_physicalPulseCoordinate {u v : ℝ} (width : u<v) (p : Icc u v) :
    sprayPulse u v width.le (physicalPulseCoordinate width p)=p := by
  apply Subtype.ext
  change u+(v-u)*((p.val-u)/(v-u))=p.val
  field_simp [(sub_pos.mpr width).ne'] <;> ring

variable (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "recipe" coupling:max strength':max => originalPulseRecipe «D» raw z m ρ θ ds coupling strength' weight
local notation "member" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)

/-- Four weak columns on the given first reference immersion determine
the physical energy even before a second horizontal immersion is chosen. -/
def materialReferencePulseEnergy (strength : ℝ) (x : M) : ℝ :=
  referencePulseEnergy (recipe ε strength) f weak member x (2*Real.pi)

local notation "energy" coupling:max strength':max =>
  materialReferencePulseEnergy «D» raw z m ρ θ ds coupling weight weak fields strength'

theorem materialReferencePulseEnergy_smooth (strength : ℝ)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    ContMDiff IM 𝓘(ℝ,ℝ) ∞ (energy ε strength) :=
  referencePulseEnergy_contMDiff (recipe ε strength) f weak member href imm fields.1 fields.2.2.2.2.2

/-- Price the angular energy of any fixed partition supplied by the first
reference. This permits the detector and the debit to share that
partition before any later arrangement of the ordinary widths. -/
theorem reference_pulse_debit_prices (metric : Reference.Draft.Metric n M)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf j))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (rangeSite : ∀ j,range (ds j)⊆Icc 0 1)
    (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (win : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b g lo₄ hi₄ δ C code) :
    ∃ cap>0,∃ limit>0,∀ ε'∈Ioc 0 limit,
      ∀ (r : OldLine n → M → ℝ) (ordRatio : Fin «D».beforePulse → ℝ) (pRatio tRatio cost : ℝ),
      0<cost → (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (r i)) →
      let Eₚ := materialReferencePulseEnergy «D» raw z m ρ θ ds ε' weight weak fields cost
      let H := materialEnergyDebit «D» raw z m ρ sf θ d ds ε' δ C code r ordRatio pRatio tRatio cost
        (fun _ => 1) Eₚ
      (∀ x,0≤Eₚ x ∧ Eₚ x≤cap) ∧ H.Smooth (n := n) ∧
        ∃ L>0,∀ A : ℝ,Phase1.IsSmoothSymmetricTensor (H.family (n := n) A) ∧
          ∀ x v,|H.family A x v v|≤L*A^2*metric.inner x v v := by
  obtain ⟨cap,hcap,bound⟩ := exists_reference_pulse_energy_cap 4
  obtain ⟨limit,positive,works⟩ := materialEnergyDebit_price_window
    (b := b) (g := g) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
    (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code) metric
    hf hflag hsite rangeSite hinner win
  refine ⟨cap,hcap,limit,positive,?_⟩
  intro ε' hε r ordRatio pRatio tRatio cost hcost hr Eₚ H
  constructor
  · exact bound (originalPulseRecipe «D» raw z m ρ θ ds ε' cost weight) f weak
      (fun i x _ => fields.2.2.2.1 i x) (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
  · have smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ Eₚ :=
      materialReferencePulseEnergy_smooth «D» raw z m ρ θ ds ε' weight weak fields cost href imm
    exact works ε' hε r ordRatio pRatio tRatio cost (fun _ => 1) Eₚ hcost hr contMDiff_const smooth

include seed in
/-- The reference partition, the angular energy bound, and the material
price are fixed independently of the later choice of a height graph,
ordinary widths, terminal rotation, and terminal frequency. -/
theorem exists_reference_pulse_debit_prices (metric : Reference.Draft.Metric n M)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf j))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (rangeSite : ∀ j,range (ds j)⊆Icc 0 1)
    (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (win : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b g lo₄ hi₄ δ C code) :
    ∃ cap>0,∃ (μ : Fin 4 → M → ℝ) (v : Fin 4 → M → Amb)
      (hw : ReferencePulseFields (f := f) μ v),∃ limit>0,∀ ε'∈Ioc 0 limit,
      ∀ (r : OldLine n → M → ℝ) (ordRatio : Fin «D».beforePulse → ℝ) (pRatio tRatio cost : ℝ),
      0<cost → (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (r i)) →
      let Eₚ := materialReferencePulseEnergy «D» raw z m ρ θ ds ε' μ v hw cost
      let H := materialEnergyDebit «D» raw z m ρ sf θ d ds ε' δ C code r ordRatio pRatio tRatio cost
        (fun _ => 1) Eₚ
      (∀ x,0≤Eₚ x ∧ Eₚ x≤cap) ∧ H.Smooth (n := n) ∧
        ∃ L>0,∀ A : ℝ,Phase1.IsSmoothSymmetricTensor (H.family (n := n) A) ∧
          ∀ x v,|H.family A x v v|≤L*A^2*metric.inner x v v := by
  obtain ⟨μ,v,hw⟩ := referencePulse_materials seed
  let fields' : ReferencePulseFields (f := f) μ v := hw
  obtain ⟨cap,positive,rest⟩ := reference_pulse_debit_prices
    (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d)
    (ds := ds) (δ := δ) (C := C) (code := code) (g := g) μ v fields' metric href imm
    hf hflag hsite rangeSite hinner win
  exact ⟨cap,positive,μ,v,fields',rest⟩

section ActualGraph

variable (r : OldLine n → M → ℝ) (ordinaryRatio : Fin «D».beforePulse → ℝ)
  (pulseRatio terminalRatio strength : ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u) (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hiu : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x)) (door : ProjectionDoor (n := n) f u)
  (widths : Fin «D».beforePulse → FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)

local notation "data₀" => recipe ε strength
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "cols₀" => actualGraphColumns data₀ f u height h₀ hiu door weak member
local notation "valid₀" => actualGraphColumns_valid data₀ f u height h₀ hu hh hiu door weak member
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
local notation "st" => realize (n := n) data₀ cols₀ graph₀ widths slopes rp up

variable (gap : ∀ j≤«D».beforePulse,
  let data := originalPulseRecipe «D» raw z m ρ θ ds ε strength weight
  let columns := actualGraphColumns data f u height h₀ hiu door weak (fun i x _ => fields.2.2.2.1 i x)
  let history := realize (n := n) data columns (Reference.referenceGraph u height h₀) widths slopes rp up
  ProjectionDoor (n := n) (history j).F (history (j+1)).F)

local notation "prior" => st «D».beforePulse
local notation "carry" => realize_carries data₀ cols₀ graph₀ widths slopes rp up valid₀ gap «D».beforePulse
local notation "speed" => incomingPulseMark data₀ cols₀ graph₀ prior valid₀ carry rp
local notation "width₄" => And.left (And.right (materialPulseInterval 4))
local notation "time₀" => (fun x : M => physicalPulseCoordinate width₄ (speed x))
local notation "radii₀" => (fun (i : OldLine n) (y : M×ℝ) => r i (Prod.fst y))
local notation "debit₀" => materialEnergyDebit «D» raw z m ρ sf θ d ds ε δ C code r ordinaryRatio
  pulseRatio terminalRatio strength (fun _ => 1) (energy ε strength)

include hu hh gap in
/-- The recursive graph reads the very energy used to price the
material debit. This holds for every angular averaging period. -/
theorem actualGraph_referencePulseMean (x : M) (period : ℝ) :
    PulseCompanion.energy period (fun t => pulseK data₀ cols₀ prior (x,t)) =
      referencePulseEnergy data₀ f weak member x period := by
  exact (pulseEnergy_from_initial data₀ cols₀ graph₀ prior valid₀ carry x period).trans
    (actualGraph_pulse_energy data₀ f u height h₀ hiu door weak member x period)

/-- On this history the old pulse supplies both the elected Fourier
slice and its slow energy. The estimate carries the very constant
previously obtained on the reference, for every allowable terminal
rotation, and is independent of the history's widths. -/
theorem actualGraph_electedPulseMean (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt width₄) radii₀ B)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (metric : Reference.Draft.Metric n M) (L : ℝ)
    (price : ∀ A x v,|(debit₀).family (n := n) A x v v|≤L*A^2*metric.inner x v v)
    (q : Raw) :
    let T := electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed (le_of_lt width₄) radii₀ B spray q time₀
    (∀ x,sprayPulse lo₄ hi₄ (le_of_lt width₄) (time₀ x)=speed x ∧
      (speed x).val∈Ioo lo₄ hi₄ ∧
      (debit₀).pulseEnergy x=PulseCompanion.energy (2*Real.pi) (fun t => pulseK data₀ cols₀ prior (x,t))) ∧
      T.install debit₀=debit₀ ∧ (∀ A x (v w : TangentSpace IM x),T.meanValue debit₀ A x v w=(debit₀).family A x v w) ∧
        ∀ A x v,|T.meanValue debit₀ A x v v|≤L*A^2*metric.inner x v v := by
  intro T
  constructor
  · intro x
    refine ⟨sprayPulse_physicalPulseCoordinate width₄ _,(incomingPulseMark_interior data₀ cols₀
      graph₀ prior valid₀ carry rp x).1,?_⟩
    change referencePulseEnergy data₀ f weak member x (2*Real.pi)=_
    exact ((pulseEnergy_from_initial data₀ cols₀ graph₀ prior valid₀ carry x (2*Real.pi)).trans
      (actualGraph_pulse_energy data₀ f u height h₀ hiu door weak member x (2*Real.pi))).symm
  · exact materialEnergyDebit_transfer_price «D» raw z m ρ sf θ d ds ε δ C code seed r ordinaryRatio
      pulseRatio terminalRatio strength (fun _ => 1) (energy ε strength) (le_of_lt width₄) B spray hn hz metric L price q time₀

end ActualGraph

#print axioms exists_reference_pulse_debit_prices
#print axioms actualGraph_electedPulseMean

section SmoothElectedSlices

open CategoryTheory
open scoped Manifold

local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "ℓ" => sprayLabel n
local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd y))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)

variable (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)

local notation "IUnit" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "Col" => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray

/-- Evaluate the smooth global sphere spray at one fixed parameter and
an arbitrary smooth marked time. The vectors are the actual elected
columns, after forgetting the normal-subtype wrapper at each point. -/
theorem elected_slice_evaluation_smooth (q : Raw) (τ : M → Pulse)
    (hτ : ContMDiff IM (𝓡∂ 1) ∞ τ) (i : OldLine n) (v : FourEnergy) :
    ContMDiff IM 𝓘(ℝ,Amb) ∞ (fun x => ((Col q τ i x v : Nrm x) : Amb)) := by
  let Ω := Ωat B radius ord
  have joint : ContMDiff (𝓘(ℝ,Raw).prod IUnit) 𝓘(ℝ,Raw) ∞
      (fun t : Raw × UnitSlow => Ω t.1 t.2) := spray.choose_spec.1
  have arg : ContMDiff IM (𝓘(ℝ,Raw).prod IUnit) ∞ (fun x : M => (q,(x,τ x))) :=
    contMDiff_const.prodMk (contMDiff_id.prodMk hτ)
  have field := contMDiff_pi_module_iff.mp (joint.comp arg) ((sprayLabel n).symm i)
  exact field.clm_apply (show ContMDiff IM 𝓘(ℝ,FourEnergy) ∞ (fun _ : M => v) from contMDiff_const)

local notation "Table" => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray
open Installation.FiniteInstallationFamily

/-- Smoothness of all four true unmasked Fourier vectors as ambient
sections, with the same amplitude normalization as the physical table. -/
theorem elected_slice_harmonics_smooth (q : Raw) (τ : M → Pulse)
    (hτ : ContMDiff IM (𝓡∂ 1) ∞ τ) (i : OldLine n) (a : Fin 2) :
    ContMDiff IM 𝓘(ℝ,Amb) ∞ (fun x => (((Table q τ).cosAccel i x a : Nrm x) : Amb)) ∧
    ContMDiff IM 𝓘(ℝ,Amb) ∞ (fun x => (((Table q τ).sinAccel i x a : Nrm x) : Amb)) := by
  have atVec := elected_slice_evaluation_smooth «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray q τ hτ i
  exact ⟨contMDiff_const.smul (atVec (EuclideanSpace.single (![0,2] a) 1)),
    contMDiff_const.smul (atVec (EuclideanSpace.single (![1,3] a) 1))⟩

#print axioms elected_slice_harmonics_smooth
end SmoothElectedSlices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
