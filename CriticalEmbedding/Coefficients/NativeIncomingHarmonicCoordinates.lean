import CriticalEmbedding.Coefficients.NativeMarkedHarmonicPrices

/-! The four residual accelerations in the elected physical table, at
the true pulse of every state carrying the original normal space. A
single material price purchases every Euclidean coordinate used by the
subsequent transported-column formula. -/

noncomputable section

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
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

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "Label" => Fin (4*n)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd (y : UnitSlow)))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)

variable (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
variable (energySpray : HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)

local notation "IUnit" => ModelWithCorners.prod IM (𝓡∂ 1)
open Installation.FiniteInstallationFamily Installation.PulseWindowAcceleration Installation.NativeAccelerationJets
local notation "T" => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray
local notation "Harm" => markedChartHarmonic «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray

private theorem coordinate_paid {J d : ℕ} {r : FiniteInstallationFamily.Scale} {V S : Set Model} {Z : Model → CriticalEmbedding.E d}
    {Q : ℝ} (hV : IsOpen V) (hS : S⊆V) (full : JetBudget J r V S Z Q) (i : Fin d) :
    JetBudget J r V S (fun y => Z y i) Q := by
  let coord : CriticalEmbedding.E d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  have unit : ‖coord‖≤1 := coord.opNorm_le_bound zero_le_one (fun u => by
    rw [one_mul]
    exact PiLp.norm_apply_le u i)
  change JetBudget J r V S (coord ∘ Z) Q
  refine ⟨coord.contDiff.comp_contDiffOn full.1,full.2.1,?_⟩
  intro a ha x hx
  have estimate := coord.norm_iteratedFDeriv_comp_left (full.1.contDiffAt (hV.mem_nhds (hS hx)))
    (show (a:ℕ∞ω)≤J by exact_mod_cast ha)
  exact (mul_le_mul_of_nonneg_left (estimate.trans (mul_le_of_le_one_left (norm_nonneg _) unit))
    (pow_nonneg r.property.le _)).trans (full.2.2 a ha x hx)

/-- Choose a price before choosing any pulse weights. For each later
recipe the four true fields and all their Euclidean coordinates use
this price at every admissible pulse width, even when the carrying
state and the responding map vary. -/
theorem elected_incoming_harmonic_coordinates {«ι» : Type*} [Finite «ι»] (k J : ℕ)
    (e : «ι» → OpenPartialHomeomorph M Model) (he : ∀ l,e l∈IsManifold.maximalAtlas IM ∞ M)
    (Kpar : Set Raw) (hpar : IsCompact Kpar) (K U : «ι» → Set Model)
    (compact : ∀ l, IsCompact (K l)) (opened : ∀ l, IsOpen (U l)) (seen : ∀ l, K l⊆U l)
    (chart : ∀ l,U l⊆(e l).target) (φ : M → ℝ) (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ) :
    ∃ Q > (0:ℝ), ∀ weight : Fin k → M → ℝ,
      (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) → (∀ i x, |weight i x|≤1) →
      ∃ rmax > (0:ℝ), rmax≤1 ∧ ∀ (base rp : FiniteInstallationFamily.Scale),(base:ℝ)≤rmax → (rp:ℝ)≤base →
      ∀ {N m' : ℕ} (data : Recipe M m' k),data.weight=weight → data.pulsePhase=φ →
      ∀ (cols : InitialColumns M N m' k) (F : M → CriticalEmbedding.E N) (prior : State M N)
        (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F prior),
      ∀ q∈Kpar,∀ (l : «ι») (V S : Set Model),IsOpen V → V⊆U l → S⊆V∩K l →
      let p := incomingPulseMark data cols F prior valid carry rp
      let table := T q (fun x => physicalPulseCoordinate (materialPulseInterval k).2.1 (p x))
      ∀ (j : OldLine n) (tag : Bool × Fin 2),
        let value (y : Model) := if tag.1 then (table.sinAccel j ((e l).symm y) tag.2 : Amb)
          else (table.cosAccel j ((e l).symm y) tag.2 : Amb)
        JetBudget J rp V S value Q ∧ (∀ y∈S,‖value y‖≤Q) ∧
          ∀ i : Fin (2*n-1),JetBudget J rp V S (fun y => value y i) Q := by
  obtain ⟨Q,pos,buy⟩ := elected_marked_harmonic_prices «D» raw z m ρ sf θ d ds ε δ C code
    seed ord radius B spray k J e he Kpar hpar K U compact opened seen chart φ hφ
  refine ⟨Q,pos,?_⟩
  intro weight reg bound
  let w (l : «ι») (y : Model) (i : Fin k) := weight i ((e l).symm y)
  have ws (l : «ι») : ContDiffOn ℝ ∞ (w l) (U l) := by
    apply contDiffOn_pi.mpr
    intro i
    exact ((reg i).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he l))).contDiffOn.mono (chart l)
  obtain ⟨rmax,hrmax,one,paid⟩ := buy w ws (fun _ x _ i => bound i _)
  refine ⟨rmax,hrmax,one,?_⟩
  intro base rp hbase below N m' data hw phase cols F st valid carry q hq l V S hV subV obs p table j tag value
  let spare (y : Model) := st.read cols.spare ((e l).symm y)
  let weak (i : Fin k) (y : Model) := st.read (cols.weak i) ((e l).symm y)
  have hp (y : Model) (_ : y∈V) : inner ℝ (spare y) (spare y)=1 := by
    let x := (e l).symm y
    exact (carry.inner_eq x _ _ (valid.spare_mem x) (valid.spare_mem x)).trans (valid.spare_inner x)
  have hv (y : Model) (_ : y∈V) (i : Fin k) (activeWeight : w l y i≠0) :
      inner ℝ (spare y) (weak i y)=0 ∧ inner ℝ (weak i y) (weak i y)=1 := by
    let x := (e l).symm y
    have nz : data.weight i x ≠ 0 := by rw [hw]; exact activeWeight
    exact ⟨(carry.inner_eq x _ _ (valid.spare_mem x) (valid.weak_mem i x nz)).trans (valid.spare_weak i x nz),
      (carry.inner_eq x _ _ (valid.weak_mem i x nz) (valid.weak_mem i x nz)).trans (valid.weak_inner i x nz)⟩
  let speed (y : Model) := ‖acceleration (spare y) (w l y) (fun i => weak i y) (φ ((e l).symm y)/(rp:ℝ))‖
  have full := paid base hbase (fun _ => rp) (fun _ => below) q hq l V S hV subV obs _ spare weak hp hv (j,tag)
  have same (y : Model) : speed y=(p ((e l).symm y)).val := by
    let x := (e l).symm y
    change ‖acceleration (st.read cols.spare x) (fun i => weight i x)
        (fun i => st.read (cols.weak i) x) (φ x/(rp:ℝ))‖ =
      ‖acceleration (st.read cols.spare x) (fun i => data.weight i x)
        (fun i => st.read (cols.weak i) x) ((rp:ℝ)⁻¹*data.pulsePhase x)‖
    rw [hw,phase,div_eq_mul_inv,mul_comm (φ x)]
  have agree : (fun y => Harm k (e l) (j,tag) (q,(y,speed y)))=value := by
    funext y
    rw [same]
    exact markedChartHarmonic_read «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray (e l) q p (j,tag) y
  change JetBudget J rp V S (fun y => Harm k (e l) (j,tag) (q,(y,speed y))) Q ∧
    (∀ y∈S,‖Harm k (e l) (j,tag) (q,(y,speed y))‖≤Q) at full
  have budget : JetBudget J rp V S value Q := by rw [← agree]; exact full.1
  refine ⟨budget,?_,coordinate_paid hV (fun _ hx => (obs hx).1) budget⟩
  intro y hy
  exact (congrArg (fun F : Model → Amb => ‖F y‖) agree).symm.trans_le (full.2 y hy)

section HistoryHarmonics
local notation "TEnergy" => electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B energySpray
local notation "HarmEnergy" => markedChartHarmonicOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B energySpray

/-- Choose a price before choosing any pulse weights. For each later
recipe the four true fields and all their Euclidean coordinates use
this price at every admissible pulse width, even when the carrying
state and the responding map vary. -/
theorem elected_incoming_harmonic_coordinatesOfEnergy {«ι» : Type*} [Finite «ι»] (k J : ℕ)
    (e : «ι» → OpenPartialHomeomorph M Model) (he : ∀ l,e l∈IsManifold.maximalAtlas IM ∞ M)
    (Kpar : Set Raw) (hpar : IsCompact Kpar) (K U : «ι» → Set Model)
    (compact : ∀ l, IsCompact (K l)) (opened : ∀ l, IsOpen (U l)) (seen : ∀ l, K l⊆U l)
    (chart : ∀ l,U l⊆(e l).target) (φ : M → ℝ) (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ) :
    ∃ Q > (0:ℝ), ∀ weight : Fin k → M → ℝ,
      (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) → (∀ i x, |weight i x|≤1) →
      ∃ rmax > (0:ℝ), rmax≤1 ∧ ∀ (base rp : FiniteInstallationFamily.Scale),(base:ℝ)≤rmax → (rp:ℝ)≤base →
      ∀ {N m' : ℕ} (data : Recipe M m' k),data.weight=weight → data.pulsePhase=φ →
      ∀ (cols : InitialColumns M N m' k) (F : M → CriticalEmbedding.E N) (prior : State M N)
        (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F prior),
      ∀ q∈Kpar,∀ (l : «ι») (V S : Set Model),IsOpen V → V⊆U l → S⊆V∩K l →
      let p := incomingPulseMark data cols F prior valid carry rp
      let table := TEnergy q (fun x => physicalPulseCoordinate (materialPulseInterval k).2.1 (p x))
      ∀ (j : OldLine n) (tag : Bool × Fin 2),
        let value (y : Model) := if tag.1 then (table.sinAccel j ((e l).symm y) tag.2 : Amb)
          else (table.cosAccel j ((e l).symm y) tag.2 : Amb)
        JetBudget J rp V S value Q ∧ (∀ y∈S,‖value y‖≤Q) ∧
          ∀ i : Fin (2*n-1),JetBudget J rp V S (fun y => value y i) Q := by
  obtain ⟨Q,pos,buy⟩ := elected_marked_harmonic_pricesOfEnergy «D» raw z m ρ sf θ d ds ε δ C code
    seed ord radius B energySpray k J e he Kpar hpar K U compact opened seen chart φ hφ
  refine ⟨Q,pos,?_⟩
  intro weight reg bound
  let w (l : «ι») (y : Model) (i : Fin k) := weight i ((e l).symm y)
  have ws (l : «ι») : ContDiffOn ℝ ∞ (w l) (U l) := by
    apply contDiffOn_pi.mpr
    intro i
    exact ((reg i).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he l))).contDiffOn.mono (chart l)
  obtain ⟨rmax,hrmax,one,paid⟩ := buy w ws (fun _ x _ i => bound i _)
  refine ⟨rmax,hrmax,one,?_⟩
  intro base rp hbase below N m' data hw phase cols F st valid carry q hq l V S hV subV obs p table j tag value
  let spare (y : Model) := st.read cols.spare ((e l).symm y)
  let weak (i : Fin k) (y : Model) := st.read (cols.weak i) ((e l).symm y)
  have hp (y : Model) (_ : y∈V) : inner ℝ (spare y) (spare y)=1 := by
    let x := (e l).symm y
    exact (carry.inner_eq x _ _ (valid.spare_mem x) (valid.spare_mem x)).trans (valid.spare_inner x)
  have hv (y : Model) (_ : y∈V) (i : Fin k) (activeWeight : w l y i≠0) :
      inner ℝ (spare y) (weak i y)=0 ∧ inner ℝ (weak i y) (weak i y)=1 := by
    let x := (e l).symm y
    have nz : data.weight i x ≠ 0 := by rw [hw]; exact activeWeight
    exact ⟨(carry.inner_eq x _ _ (valid.spare_mem x) (valid.weak_mem i x nz)).trans (valid.spare_weak i x nz),
      (carry.inner_eq x _ _ (valid.weak_mem i x nz) (valid.weak_mem i x nz)).trans (valid.weak_inner i x nz)⟩
  let speed (y : Model) := ‖acceleration (spare y) (w l y) (fun i => weak i y) (φ ((e l).symm y)/(rp:ℝ))‖
  have full := paid base hbase (fun _ => rp) (fun _ => below) q hq l V S hV subV obs _ spare weak hp hv (j,tag)
  have same (y : Model) : speed y=(p ((e l).symm y)).val := by
    let x := (e l).symm y
    change ‖acceleration (st.read cols.spare x) (fun i => weight i x)
        (fun i => st.read (cols.weak i) x) (φ x/(rp:ℝ))‖ =
      ‖acceleration (st.read cols.spare x) (fun i => data.weight i x)
        (fun i => st.read (cols.weak i) x) ((rp:ℝ)⁻¹*data.pulsePhase x)‖
    rw [hw,phase,div_eq_mul_inv,mul_comm (φ x)]
  have agree : (fun y => HarmEnergy k (e l) (j,tag) (q,(y,speed y)))=value := by
    funext y
    rw [same]
    exact markedChartHarmonic_readOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B energySpray (e l) q p (j,tag) y
  change JetBudget J rp V S (fun y => HarmEnergy k (e l) (j,tag) (q,(y,speed y))) Q ∧
    (∀ y∈S,‖HarmEnergy k (e l) (j,tag) (q,(y,speed y))‖≤Q) at full
  have budget : JetBudget J rp V S value Q := by rw [← agree]; exact full.1
  refine ⟨budget,?_,coordinate_paid hV (fun _ hx => (obs hx).1) budget⟩
  intro y hy
  exact (congrArg (fun F : Model → Amb => ‖F y‖) agree).symm.trans_le (full.2 y hy)

end HistoryHarmonics

#print axioms elected_incoming_harmonic_coordinates
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
