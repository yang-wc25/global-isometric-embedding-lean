import CriticalEmbedding.Coefficients.NativeCompactPulseRange
import CriticalEmbedding.Coefficients.NativeElectedPulseMean

/-! A common pre-pulse price for the four original harmonic acceleration
vectors. The fields are evaluated in the elected normal spray at the
actual incoming speed. The price precedes the weights, responding
graph, carried vectors and all positive physical widths. -/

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

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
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

open Installation.FiniteInstallationFamily Installation.PulseWindowAcceleration Installation.NativeAccelerationJets
local notation "T" => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray
local notation "Z" => Raw × (Model × ℝ)
local notation "Entry" => OldLine n × (Bool × Fin 2)

/-- The ambient value of a true unmasked cosine or sine slot, on one
material chart, at a free real speed. -/
def markedChartHarmonic (k : ℕ) (e : OpenPartialHomeomorph M Model) (j : Entry) (p : Z) : Amb :=
  let x := e.symm p.2.1
  let table := T p.1 (fun _ => pulseChartCoordinate k p.2.2)
  if j.2.1 then (table.sinAccel j.1 x j.2.2 : Amb) else (table.cosAccel j.1 x j.2.2 : Amb)

local notation "Harm" => markedChartHarmonic «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray

private def markedFieldDomain (k : ℕ) (e : OpenPartialHomeomorph M Model) : Set Z :=
  univ ×ˢ (e.target ×ˢ Ioo (materialPulseLower k) (materialPulseUpper k))

private theorem markedFieldDomain_open (k : ℕ) (e : OpenPartialHomeomorph M Model) :
    IsOpen (markedFieldDomain (n := n) k e) :=
  isOpen_univ.prod (e.open_target.prod isOpen_Ioo)

/-- Regularity in all Euclidean parameters, with the actual manifold
inverse chart and the open physical speed interval. -/
theorem markedChartHarmonic_regular (k : ℕ) (e : OpenPartialHomeomorph M Model)
    (he : e∈IsManifold.maximalAtlas IM ∞ M) (j : Entry) :
    ContDiffOn ℝ ∞ (Harm k e j) (markedFieldDomain k e) := by
  let V := markedFieldDomain (n := n) k e
  let Ω := Ωat B radius ord
  have joint : ContMDiff (𝓘(ℝ,Raw).prod IUnit) 𝓘(ℝ,Raw) ∞
      (fun t : Raw × UnitSlow => Ω t.1 t.2) := spray.choose_spec.1
  have qsm : ContMDiffOn 𝓘(ℝ,Z) 𝓘(ℝ,Raw) ∞ (fun t : Z => t.1) V :=
    (contDiff_fst.contMDiff).contMDiffOn
  have xsm : ContMDiffOn 𝓘(ℝ,Z) IM ∞ (fun t : Z => e.symm t.2.1) V :=
    (contMDiffOn_symm_of_mem_maximalAtlas he).comp
      ((contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn) (fun _ ht => ht.2.1)
  have tsm : ContMDiffOn 𝓘(ℝ,Z) (𝓡∂ 1) ∞ (fun t : Z => pulseChartCoordinate k t.2.2) V :=
    (pulseChartCoordinate_smooth k).comp
      ((contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn) (fun _ ht => ht.2.2)
  have args := qsm.prodMk (xsm.prodMk tsm)
  have field := contMDiffOn_pi_module_iff.mp (joint.comp_contMDiffOn args) ((sprayLabel n).symm j.1)
  have acc (v : FourEnergy) : ContDiffOn ℝ ∞
      (fun t : Z => Ω t.1 (e.symm t.2.1,pulseChartCoordinate k t.2.2) ((sprayLabel n).symm j.1) v) V :=
    (field.clm_apply (show ContMDiffOn 𝓘(ℝ,Z) 𝓘(ℝ,FourEnergy) ∞ (fun _ : Z => v) V
      from contMDiffOn_const)).contDiffOn
  rcases j with ⟨i,harmonic,a⟩
  cases harmonic
  · exact contDiffOn_const.smul (acc (EuclideanSpace.single (![0,2] a) 1))
  · exact contDiffOn_const.smul (acc (EuclideanSpace.single (![1,3] a) 1))

/-- Pointwise identification uses the physical pulse's own chart
coordinate and the same global rotated column. -/
theorem markedChartHarmonic_read {k : ℕ} (e : OpenPartialHomeomorph M Model)
    (q : Raw) (speed : M → Icc (materialPulseLower k) (materialPulseUpper k))
    (j : Entry) (y : Model) :
    let x := e.symm y
    let table := T q (fun x => physicalPulseCoordinate (materialPulseInterval k).2.1 (speed x))
    Harm k e j (q,(y,(speed x).val))=
      if j.2.1 then (table.sinAccel j.1 x j.2.2 : Amb) else (table.cosAccel j.1 x j.2.2 : Amb) := by
  intro x table
  unfold markedChartHarmonic
  simp only [pulseChartCoordinate_read] <;> rfl

/-- Derivative and value prices of all four actual slots on every
buffered chart, uniform in a compact set of rotation parameters.
The width cutoff may depend on the later weights. The price does not. -/
theorem elected_marked_harmonic_prices {«ι» : Type*} [Finite «ι»] (k J : ℕ)
    (e : «ι» → OpenPartialHomeomorph M Model) (he : ∀ l,e l∈IsManifold.maximalAtlas IM ∞ M)
    (Kpar : Set Raw) (hpar : IsCompact Kpar) (K U : «ι» → Set Model)
    (compact : ∀ l, IsCompact (K l)) (opened : ∀ l, IsOpen (U l)) (seen : ∀ l, K l⊆U l)
    (chart : ∀ l,U l⊆(e l).target)
    (φ : M → ℝ) (smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ) :
    ∃ Q > (0:ℝ), ∀ w : «ι» → Model → Fin k → ℝ,
      (∀ l,ContDiffOn ℝ ∞ (w l) (U l)) → (∀ l,∀ x∈U l,∀ i,|w l x i|≤1) →
      ∃ rmax > (0:ℝ), rmax≤1 ∧ ∀ r₀ : Installation.FiniteInstallationFamily.Scale,(r₀:ℝ)≤rmax →
      ∀ rp : «ι» → Installation.FiniteInstallationFamily.Scale,(∀ l,(rp l:ℝ)≤r₀) → ∀ q∈Kpar,
      ∀ (l : «ι») (V S : Set Model),IsOpen V → V⊆U l → S⊆V∩K l →
      ∀ (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
        (p : Model → Y) (v : Fin k → Model → Y),
      (∀ x∈V,inner ℝ (p x) (p x)=1) →
      (∀ x∈V,∀ i,w l x i≠0 → inner ℝ (p x) (v i x)=0 ∧ inner ℝ (v i x) (v i x)=1) →
      let speed (x : Model) := ‖acceleration (p x) (w l x) (fun i => v i x) (φ ((e l).symm x)/(rp l:ℝ))‖
      ∀ j : Entry,JetBudget J (rp l) V S (fun x => Harm k (e l) j (q,(x,speed x))) Q ∧
        ∀ x∈S,‖Harm k (e l) j (q,(x,speed x))‖≤Q := by
  classical
  let domains (l : «ι») (_ : Entry) := markedFieldDomain (n := n) k (e l)
  let phase (l : «ι») := φ ∘ ((e l).symm : Model → M)
  have hs (l : «ι») : ContDiffOn ℝ ∞ (phase l) (U l) :=
    ((smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he l))).contDiffOn).mono (chart l)
  obtain ⟨Q,hQ,pay⟩ := exists_prepaid_marked_pulse_price_bank k J Kpar K U (fun _ => feasiblePulseRange k)
    hpar compact opened seen (fun _ => feasiblePulseRange_compact k) (fun l j => Harm k (e l) j)
    domains (fun l _ => markedFieldDomain_open k (e l))
    (fun l j => markedChartHarmonic_regular «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray k (e l) (he l) j)
    (fun l _ z hz => ⟨mem_univ _,chart l (seen l hz.2.1),feasiblePulseRange_inside k hz.2.2⟩) phase hs
  refine ⟨Q,hQ,?_⟩
  intro w regular bound
  obtain ⟨rmax,hrmax,unit,bank⟩ := pay w regular bound
  refine ⟨rmax,hrmax,unit,?_⟩
  intro r₀ hr₀ rp hrp q hq l V S hV sub obs Y _ _ p v hp hv speed j
  have hit (x : Model) (hx : x∈V) : speed x∈feasiblePulseRange k :=
    acceleration_mem_feasible _ _ _ _ (hp x hx) (bound l x (sub hx)) (hv x hx)
  exact bank r₀ hr₀ rp hrp q hq l V S hV sub obs Y p v hp hv
    (fun _ x hx => ⟨mem_univ _,chart l (sub hx),feasiblePulseRange_inside k (hit x hx)⟩)
    (fun x hx => hit x (obs hx).1) j

#print axioms markedChartHarmonic_read
#print axioms elected_marked_harmonic_prices
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
