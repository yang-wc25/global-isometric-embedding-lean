import CriticalEmbedding.Coefficients.NativeIncomingHarmonicCoordinates
import CriticalEmbedding.Coefficients.NativeBufferedSlotTransport
import CriticalEmbedding.Coefficients.NativeCriticalHistoryTransport

/-! All four angular coefficients of the elected table have a common
carried price on the physical, already purchased ordinary and pulse
history. The estimate holds for the original chart reader and the
actual final weak isometry on the critical graph. -/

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
open Convergence Convergence.Smoothing CriticalEmbedding.Reference
local notation "bCount" => «D».beforePulse
local notation "hsize" => inventory_target_size «D»

variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M} (U : PrefixChartCollars atlas «D».beforePulse)
  (data : Recipe M «D».beforePulse 4) (J : ℕ) (h₇ : 7≤n) (q : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n) (up low P C₀ : ℝ)

include h₇ in
/-- The same reference columns are read through the responding graph
and every subsequent polar transport. Their value and derivative
prices are elected before that response, all radii, and the terminal
ratio. -/
theorem elected_carried_harmonic_slots
    (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (ordinary : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase j))
    (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (ws : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight j)) (wb : ∀ j x,|data.weight j x|≤1)
    (hl : 0<low) (hp : 0≤P) (hc : 0≤C₀) :
    ∃ cost : «ι» → ℝ,(∀ l,0<cost l) ∧ ∀ (u : M → Amb) (height : M → CriticalEmbedding.E (bCount+1)) (s : ℝ)
      (hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u) (iu : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x))
      (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (bCount+1)) ∞ height) (door : ProjectionDoor (n:=n) f u)
      (weak : Fin 4 → M → Amb) (mem : ∀ i x,data.weight i x≠0 → weak i x∈Nrm x)
      (unit : ∀ i x,data.weight i x≠0 → inner ℝ (weak i x) (weak i x)=1),
      let room := hsize
      let init := initialHeightGraph room s u height
      let bank := actualHeightColumns room data f u height s iu door weak mem
      let valid := actualHeightColumns_valid room data f u height s hu hh iu door weak mem wb unit
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ init → ∃ cutoff> (0:ℝ),cutoff≤1 ∧
      ∀ (base : FiniteInstallationFamily.Scale),(base:ℝ)≤cutoff → ∀ (r : Fin bCount → FiniteInstallationFamily.Scale) (p e : FiniteInstallationFamily.Scale)
        (t : Fin (bCount+1) → ℝ) (τ target A err : ℝ),
      NativePrefixPayment U data bank init J t τ target A base r p e →
      FixedPrefixChartPrices U data bank init J t τ target A base r p up low P C₀ err →
      let L := A/(base:ℝ)
      let μ := fun i => L*(r i:ℝ)
      let st := realize (n:=n) data bank init r μ p (L*(p:ℝ))
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (st j).F (st (j+1)).F,
      let carry := realize_carries data bank init r μ p (L*(p:ℝ)) valid doors bCount
      let mark := incomingPulseMark data bank init (st bCount) valid carry p
      let table := T q (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (mark x))
      let Q := sameHistoryTerminalWeakIsometry room data f u height s hu hh iu door weak mem wb unit
        r μ p (L*(p:ℝ)) doors
      ∀ (l : «ι») (S : Set Model),S⊆U.patch l →
      let foot := ((atlas.chart l).symm : Model → M)
      -- Registration changes only slow and the row labels. Both acceleration
      -- projections below are definitionally those of the pulled-back table.
      let Tc := terminalFourierChartData table foot
      let loc := realize (n:=n) (data.inChart (atlas.chart l)) (bank.inChart (atlas.chart l))
        (init ∘ foot) r μ p (L*(p:ℝ)) (bCount+1)
      ∀ (j : OldLine n) (tag : Bool × Fin 2),
      let slot := fun y => if tag.1 then Tc.sinAccel j y tag.2 else Tc.cosAccel j y tag.2
      JetBudget (J+1) p (U.patch l) S
        (loc.read (fun y => actualHeightWeakReader room f u door (foot y) (slot y))) (cost l) ∧
        JetBudget (J+1) p (U.patch l) S (fun y => Q (foot y) (slot y)) (cost l) := by
  classical
  obtain ⟨H,hH,early⟩ := elected_incoming_harmonic_coordinates «D» raw z m ρ sf θ d ds ε δ C code seed
    ord radius B spray 4 (J+1) atlas.chart atlas.smoothChart ({q}:Set Raw) isCompact_singleton
    U.pulse (fun l => U.domain l bCount) U.pulse_compact (fun l => U.domain_open l bCount)
    U.pulse_domain (fun l => U.domain_target l bCount) data.pulsePhase hφ
  obtain ⟨rmax,hrmax,_,coords⟩ := early data.weight ws wb
  obtain ⟨cost,positive,transport⟩ := paid_prefix_slot_transport
    (Reg:=Register n) (Res:=OldLabel n) (Mode:=PublicMode n)
    U data J (hsize) f up low P C₀ H hf inj ordinary hφ ws wb hl hp hc hH.le
  refine ⟨cost,positive,?_⟩
  intro u height s hu iu hh door weak mem unit room init bank valid hinit
  obtain ⟨limit,hlimit,unitLimit,carried⟩ := transport u height s hu iu hh door weak mem unit hinit
  refine ⟨min limit rmax,lt_min hlimit hrmax,(min_le_left _ _).trans unitLimit,?_⟩
  intro base hbase r p e t τ target A err pay fixed L μ st
  obtain ⟨doors,read⟩ := carried base (hbase.trans (min_le_left _ _)) r p e t τ target A err pay fixed
  refine ⟨doors,?_⟩
  intro carry mark table Q l S obs foot Tc loc j tag slot
  have pbase : (p:ℝ)≤base := by
    have nest (i : ℕ) (hi : i≤bCount) : (previousWidth base r i : ℝ)≤base := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        let a : Fin bCount := ⟨i,by omega⟩
        rw [show i+1=a.val+1 from rfl,previousWidth_succ]
        exact (pay.ordinary_nesting a).trans (ih (by omega))
    exact pay.pulse_nesting.trans (nest bCount le_rfl)
  have harmonic := coords base p (hbase.trans (min_le_right _ _)) pbase data rfl rfl bank init
    (st bCount) valid carry q (Set.mem_singleton q) l (U.patch l) S (U.patch_open l)
    ((U.patch_pulse l).trans (U.pulse_domain l)) (fun y hy => ⟨obs hy,U.patch_pulse l (obs hy)⟩)
  let all := (Finset.univ : Finset (OldLabel n))
  have each (a : ↥all) (tag' : Bool × Fin 2) (i : Fin (2*n-1)) :
      JetBudget (J+1) p (U.patch l) S (fun y =>
        ((if tag'.1 then Tc.sinAccel a y tag'.2 else Tc.cosAccel a y tag'.2 : Nrm (foot y)) : Amb) i) H := by
    rcases tag' with ⟨s,h⟩
    cases s
    · exact (harmonic a (false,h)).2.2 i
    · exact (harmonic a (true,h)).2.2 i
  exact read l all Tc S obs each ⟨j,Finset.mem_univ _⟩ tag

section HistoryHarmonics
local notation "TEnergy" => electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B energySpray

include h₇ in
/-- The same reference columns are read through the responding graph
and every subsequent polar transport. Their value and derivative
prices are elected before that response, all radii, and the terminal
ratio. -/
theorem elected_carried_harmonic_slotsOfEnergy
    (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (ordinary : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase j))
    (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (ws : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight j)) (wb : ∀ j x,|data.weight j x|≤1)
    (hl : 0<low) (hp : 0≤P) (hc : 0≤C₀) :
    ∃ cost : «ι» → ℝ,(∀ l,0<cost l) ∧ ∀ (u : M → Amb) (height : M → CriticalEmbedding.E (bCount+1)) (s : ℝ)
      (hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u) (iu : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x))
      (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (bCount+1)) ∞ height) (door : ProjectionDoor (n:=n) f u)
      (weak : Fin 4 → M → Amb) (mem : ∀ i x,data.weight i x≠0 → weak i x∈Nrm x)
      (unit : ∀ i x,data.weight i x≠0 → inner ℝ (weak i x) (weak i x)=1),
      let room := hsize
      let init := initialHeightGraph room s u height
      let bank := actualHeightColumns room data f u height s iu door weak mem
      let valid := actualHeightColumns_valid room data f u height s hu hh iu door weak mem wb unit
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ init → ∃ cutoff> (0:ℝ),cutoff≤1 ∧
      ∀ (base : FiniteInstallationFamily.Scale),(base:ℝ)≤cutoff → ∀ (r : Fin bCount → FiniteInstallationFamily.Scale) (p e : FiniteInstallationFamily.Scale)
        (t : Fin (bCount+1) → ℝ) (τ target A err : ℝ),
      NativePrefixPayment U data bank init J t τ target A base r p e →
      FixedPrefixChartPrices U data bank init J t τ target A base r p up low P C₀ err →
      let L := A/(base:ℝ)
      let μ := fun i => L*(r i:ℝ)
      let st := realize (n:=n) data bank init r μ p (L*(p:ℝ))
      ∃ doors : ∀ j≤bCount,ProjectionDoor (n:=n) (st j).F (st (j+1)).F,
      let carry := realize_carries data bank init r μ p (L*(p:ℝ)) valid doors bCount
      let mark := incomingPulseMark data bank init (st bCount) valid carry p
      let table := TEnergy q (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (mark x))
      let Q := sameHistoryTerminalWeakIsometry room data f u height s hu hh iu door weak mem wb unit
        r μ p (L*(p:ℝ)) doors
      ∀ (l : «ι») (S : Set Model),S⊆U.patch l →
      let foot := ((atlas.chart l).symm : Model → M)
      -- Registration changes only slow and the row labels. Both acceleration
      -- projections below are definitionally those of the pulled-back table.
      let Tc := terminalFourierChartData table foot
      let loc := realize (n:=n) (data.inChart (atlas.chart l)) (bank.inChart (atlas.chart l))
        (init ∘ foot) r μ p (L*(p:ℝ)) (bCount+1)
      ∀ (j : OldLine n) (tag : Bool × Fin 2),
      let slot := fun y => if tag.1 then Tc.sinAccel j y tag.2 else Tc.cosAccel j y tag.2
      JetBudget (J+1) p (U.patch l) S
        (loc.read (fun y => actualHeightWeakReader room f u door (foot y) (slot y))) (cost l) ∧
        JetBudget (J+1) p (U.patch l) S (fun y => Q (foot y) (slot y)) (cost l) := by
  classical
  obtain ⟨H,hH,early⟩ := elected_incoming_harmonic_coordinatesOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed
    ord radius B energySpray 4 (J+1) atlas.chart atlas.smoothChart ({q}:Set Raw) isCompact_singleton
    U.pulse (fun l => U.domain l bCount) U.pulse_compact (fun l => U.domain_open l bCount)
    U.pulse_domain (fun l => U.domain_target l bCount) data.pulsePhase hφ
  obtain ⟨rmax,hrmax,_,coords⟩ := early data.weight ws wb
  obtain ⟨cost,positive,transport⟩ := paid_prefix_slot_transport
    (Reg:=Register n) (Res:=OldLabel n) (Mode:=PublicMode n)
    U data J (hsize) f up low P C₀ H hf inj ordinary hφ ws wb hl hp hc hH.le
  refine ⟨cost,positive,?_⟩
  intro u height s hu iu hh door weak mem unit room init bank valid hinit
  obtain ⟨limit,hlimit,unitLimit,carried⟩ := transport u height s hu iu hh door weak mem unit hinit
  refine ⟨min limit rmax,lt_min hlimit hrmax,(min_le_left _ _).trans unitLimit,?_⟩
  intro base hbase r p e t τ target A err pay fixed L μ st
  obtain ⟨doors,read⟩ := carried base (hbase.trans (min_le_left _ _)) r p e t τ target A err pay fixed
  refine ⟨doors,?_⟩
  intro carry mark table Q l S obs foot Tc loc j tag slot
  have pbase : (p:ℝ)≤base := by
    have nest (i : ℕ) (hi : i≤bCount) : (previousWidth base r i : ℝ)≤base := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        let a : Fin bCount := ⟨i,by omega⟩
        rw [show i+1=a.val+1 from rfl,previousWidth_succ]
        exact (pay.ordinary_nesting a).trans (ih (by omega))
    exact pay.pulse_nesting.trans (nest bCount le_rfl)
  have harmonic := coords base p (hbase.trans (min_le_right _ _)) pbase data rfl rfl bank init
    (st bCount) valid carry q (Set.mem_singleton q) l (U.patch l) S (U.patch_open l)
    ((U.patch_pulse l).trans (U.pulse_domain l)) (fun y hy => ⟨obs hy,U.patch_pulse l (obs hy)⟩)
  let all := (Finset.univ : Finset (OldLabel n))
  have each (a : ↥all) (tag' : Bool × Fin 2) (i : Fin (2*n-1)) :
      JetBudget (J+1) p (U.patch l) S (fun y =>
        ((if tag'.1 then Tc.sinAccel a y tag'.2 else Tc.cosAccel a y tag'.2 : Nrm (foot y)) : Amb) i) H := by
    rcases tag' with ⟨s,h⟩
    cases s
    · exact (harmonic a (false,h)).2.2 i
    · exact (harmonic a (true,h)).2.2 i
  exact read l all Tc S obs each ⟨j,Finset.mem_univ _⟩ tag

end HistoryHarmonics

#print axioms elected_carried_harmonic_slots
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
