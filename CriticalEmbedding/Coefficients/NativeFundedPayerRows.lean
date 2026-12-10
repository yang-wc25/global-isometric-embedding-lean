import CriticalEmbedding.Coefficients.OriginalPulsePacketElection
import CriticalEmbedding.Coefficients.NativeFundedShapeDomains
import CriticalEmbedding.Coefficients.NativeInvoiceGluing
import CriticalEmbedding.Endpoint.RealizedShapeHistory
import GlobalEmbedding.Paper.FreeGramRightInverse

/-! The supported ordinary payer is the same row of the complete
post-pulse frame, including at boundary points of its charged copies. -/

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Function Set Filter Manifold Matrix Bundle GlobalEmbedding.Paper
open Installation.PolarGap Installation.NativeAccelerationJets Installation.DonorGramJets
  Installation.NativeCircleJets Installation.NativeCircleStage CriticalEmbedding.Reference
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram GlobalEmbedding.NormalPolar
open NativeStress Continuation DenseRewrittenFunding DenseFundedCharacters Incidence Incidence.OldRows
  Incidence.OldClassification Incidence.MasterGroup Incidence.FundedGraph Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.SharpBaseline Incidence.PhysicalRegister Incidence.ActualCopies
  Incidence.DetectorElection Installation Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
  Installation.TerminalShapeBudget Installation.FiniteInstallationFamily Convergence Convergence.Smoothing
  Installation.ElectedHarmonics Stress Endpoint
open scoped Classical ContDiff Topology BigOperators InnerProductSpace AtlasParameterInstances

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

section PayerGraph
local notation "Width" => FiniteInstallationFamily.Scale
local instance {p : ℕ} (S : Submodule ℝ (Eu p)) : CompleteSpace S :=
  FiniteDimensional.complete ℝ S

section Splitting

variable {n d m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)

/-- The graph polar gives both parts of the initial normal in one map.
The target is the normal of the actual graph, before the first corrugation. -/
private def terminalGraphSeed (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (x : M) :
    WithLp 2 (Eu (m+1) × normalSpace (I:=IM) P x) →ₗᵢ[ℝ]
      normalSpace (I:=IM) (Reference.referenceGraph u b δ) x :=
  let L := graphSplitReader (actualGraphSlope u b δ hi x) (horizontalPolarReader P u door x)
  let into := L.toLinearMap.codRestrict (normalSpace (I:=IM) (Reference.referenceGraph u b δ) x)
    (fun z => by
      rw [actualGraphNormal_eq u b δ hu hb hi x]
      exact graphSplitReader_mem _ _ z)
  into.isometryOfInner (fun z t => L.inner_map_map z t)

/-- This reader uses the last state of the very recursion for which the
adjacent normal projection doors were bought. -/
private def realizedTerminalSplit (data : Recipe M m k) (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (weak : Fin k → M → Eu d)
    (hw : ∀ i x, data.weight i x ≠ 0 → weak i x ∈ normalSpace (I:=IM) P x)
    (weight : ∀ i x, |data.weight i x|≤1)
    (unit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (weak i x) (weak i x)=1)
    (r : Fin m → Width) (μ : Fin m → ℝ) (rp : Width) (up : ℝ)
    (doors : let cols := actualGraphColumns data P u b δ hi door weak hw
      let st := realize (n:=n) data cols (Reference.referenceGraph u b δ) r μ rp up
      ∀ j ≤ m, ProjectionDoor (n:=n) (st j).F (st (j+1)).F) (x : M) :
    WithLp 2 (Eu (m+1) × normalSpace (I:=IM) P x) →ₗᵢ[ℝ] Eu (d+(m+1)) :=
  let cols := actualGraphColumns data P u b δ hi door weak hw
  let valid := actualGraphColumns_valid data P u b δ hu hb hi door weak hw weight unit
  let carry := realize_carries data cols (Reference.referenceGraph u b δ) r μ rp up valid doors (m+1)
  (carry.normalIsometry x).comp (terminalGraphSeed P u b δ hu hb hi door x)

/-- Evaluation on a vertical vector and a horizontal normal uses one
post-pulse operator on the sum of the two true graph vectors. -/
private theorem realizedTerminalSplit_apply (data : Recipe M m k) (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (weak : Fin k → M → Eu d)
    (hw : ∀ i x, data.weight i x ≠ 0 → weak i x ∈ normalSpace (I:=IM) P x)
    (weight : ∀ i x, |data.weight i x|≤1)
    (unit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (weak i x) (weak i x)=1)
    (r : Fin m → Width) (μ : Fin m → ℝ) (rp : Width) (up : ℝ)
    (doors : let cols := actualGraphColumns data P u b δ hi door weak hw
      let st := realize (n:=n) data cols (Reference.referenceGraph u b δ) r μ rp up
      ∀ j ≤ m, ProjectionDoor (n:=n) (st j).F (st (j+1)).F)
    (x : M) (a : Eu (m+1)) (v : normalSpace (I:=IM) P x) :
    let cols := actualGraphColumns data P u b δ hi door weak hw
    let st := realize (n:=n) data cols (Reference.referenceGraph u b δ) r μ rp up
    realizedTerminalSplit data P u b δ hu hb hi door weak hw weight unit r μ rp up doors x
      (WithLp.toLp 2 (a,v)) =
      (st (m+1)).G x (graphVerticalReader (actualGraphSlope u b δ hi x) a +
        graphHorizontalReader (m+1) (horizontalPolarReader P u door x) v) := rfl
end Splitting

section HistoryFields
variable {n d m k : ℕ} {M : Type*}
local notation "Src" => Eu n
private def terminalHistoryPhase (data : Recipe M m k) (inv : Src → M) (a : Fin (m+1)) : Src → ℝ :=
  Fin.lastCases (data.pulsePhase ∘ inv) (fun i => data.phase i ∘ inv) a

private def terminalHistoryStrength (data : Recipe M m k) (cols : InitialColumns M (d+(m+1)) m k)
    (pre : State M (d+(m+1))) (rp : Width) (inv : Src → M) (a : Fin (m+1)) : Src → ℝ :=
  Fin.lastCases (fun x => data.pulseAmplitude (inv x) *
    ‖pulseK data cols pre (inv x,(rp:ℝ)⁻¹ * data.pulsePhase (inv x))‖)
    (fun i => data.amplitude i ∘ inv) a
end HistoryFields
end PayerGraph

section Invoice
open Endpoint.InvoicePrimitives DirectedMasterFunding Installation.MasterSeparationWindow
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory (IM n) M n pos)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable {Ord : Type*} {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

local notation "R" η => typeSites (fun s => tsupport (η s)) upperSiteLabel (fundedReceiver «D».name)

private theorem fundedEarlierSlot_cast (j : FullPositions n pos (Fin «D».ordinaryCount))
    (apart : j ≠ ordinaryName («D».reserve ⟨0,by positivity⟩)) :
    (fundedEarlierSlot «D» j apart).castSucc = «D».name.symm j := Fin.ext rfl

private theorem bankPayer_cast (a : Fin 2) (j : PaidName (Quints n) (Triples n)) :
    (bankPayer «D» a j).castSucc = «D».name.symm (.inr (a,j)) := fundedEarlierSlot_cast _ _ _

private theorem pointPayer_cast (p : RetainedPlanePoint n) :
    (pointPayer «D» p).castSucc = «D».name.symm (.inl (.inl p)) := fundedEarlierSlot_cast _ _ _

private theorem flagPayer_cast (f : Edge (oldIncidence pos)) :
    (flagPayer «D» f).castSucc = «D».name.symm (.inl (.inr (.inl f))) := fundedEarlierSlot_cast _ _ _

private theorem receiverFiveNames_copyOf (s : Site) (p : Primary (count n)) (b : Fin 2) (t : Fin 5) :
    copyOf («D».name (receiverFiveNames «D» s p b t).castSucc) =
      some ((fundedReceiver «D».name (retainedTerminalTarget «D» s),.inl (p,paidSiteColor s)),b) := by
  change copyOf («D».name (bankPayer «D» _ _).castSucc) = _
  rw [bankPayer_cast,«D».name.apply_symm_apply]
  rfl

private theorem pairThreeNames_copyOf (a : Fin 2) (j : PairIndex (count n)) (b : Fin 2) (t : Fin 3) :
    copyOf («D».name (pairThreeNames «D» a (j,b) t).castSucc) = some ((a,.inr j),b) := by
  change copyOf («D».name (bankPayer «D» _ _).castSucc) = _
  rw [bankPayer_cast,«D».name.apply_symm_apply]
  rfl

private def registeredTerminalFourier {W : Eu n → Type*} {Nmin : Fin 2 → ℕ}
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W)
    (z : NativeInteger n pos Nmin) (raw : «D».Inputs → M → ℝ) (inv : Eu n → M) :
    TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W :=
  withElectedRows {T with slow := fun x => masterSlowMap (fundedTorusAxis n) raw (inv x)}
    Sigma.fst (@firstPublic n) (@secondPublic n) Installation.MasterSeparationWindow.register z.oldRows z.elementary

local notation "Src" => Eu n
variable {O : Type*}

private abbrev nativeSiteMenu (base : SlowDebit.FourPartData O (OldLabel n) Ax (PublicMode n) Site Src)
    (cut : Site → M → ℝ) (inv : Src → M) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (V : Ax → Fin (colors n) → ℝ) :=
  SiteCodeMenu.fromCode base (retainedTerminalTarget «D») (fun s => cut s ∘ inv) (fundedReceiver «D».name) C V

private def nativeOptionalMask (sf : OldLine n → M → ℝ) (η : Site → M → ℝ) (i : OldLine n) : M → ℝ :=
  let ren := «D».name.trans expandName
  let tag (s : Site) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
  oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel η) i

/-- Install the optional mask of the elected physical coefficient
window on the actual residual acceleration labels. The tensor rows and
the terminal primitive keep their physical labels. -/
private def withNativeResidualMasks {O : Type*}
    (base : SlowDebit.FourPartData O (OldLabel n) Ax (PublicMode n) Site (Eu n))
    (sf : OldLine n → M → ℝ) (η : Site → M → ℝ) (inv : Eu n → M) :=
  {base with residualMask := fun i => nativeOptionalMask «D» sf η i ∘ inv}

/-- The old pulse keeps its actual radial amplitude. Only earlier
ordinary axes use the paid inverse strength. -/
private def payerHistoryStrength (σ : Site → M → ℝ) (C : ℝ) (pulse : M → ℝ) (i : Ax) : M → ℝ :=
  Fin.lastCases pulse (fun j : Fin «D».beforePulse => physicalDonorWeight σ upperSiteLabel C j.castSucc) i

private theorem fraction_full_of_off (σ : Site → M → ℝ) (i : Ax) (x : M)
    (off : ∀ s, retainedTerminalTarget «D» s=i → σ s x=0) :
    donorFraction σ upperSiteLabel i x=1 := by
  apply Finset.prod_eq_one
  intro s hs
  rw [off s (Finset.mem_filter.mp hs).2,sub_zero]

/-- The already elected good-copy sets computed with the outer
selector also give a full *inner* strength at every named private
quintuple or triple slot, including the whole closed support. -/
private theorem inner_fraction_of_copy (σ ds : Site → M → ℝ)
    (nested : ∀ s, tsupport (σ s) ⊆ interior {x | ds s x=1})
    (i : Ax) (group : DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n)))
    (b : Fin 2) (slot : copyOf («D».name i)=some (group,b)) (x : M)
    (good : x∈goodCopy (fun s => tsupport (ds s)) upperSiteLabel «D».name group b) :
    donorFraction σ upperSiteLabel i x=1 := by
  apply fraction_full_of_off «D»
  intro s hs
  by_contra nz
  have one : x ∈ {y | ds s y=1} := interior_subset (nested s (subset_tsupport _ nz))
  exact good ⟨s,subset_tsupport _ ((show ds s x=1 from one).trans_ne one_ne_zero),by rw [show upperSiteLabel s=i from hs,slot]⟩

private theorem optional_mask_kills_point (sf : OldLine n → M → ℝ) (ds : Site → M → ℝ)
    (s : Site) (p : RetainedPlanePoint n) (i : OldLine n) (inc : p∈oldRetainedLines n pos i)
    (owner : retainedTerminalTarget «D» s=(pointPayer «D» p).castSucc) (x : M) (full : ds s x=1) :
    nativeOptionalMask «D» sf ds i x=0 := by
  let ren := «D».name.trans expandName
  let tag (u : Site) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel u))
  have named : «D».name (upperSiteLabel s)=.inl (.inl p) := by
    rw [show upperSiteLabel s=(pointPayer «D» p).castSucc from owner,pointPayer_cast,«D».name.apply_symm_apply]
  have old : ren (upperSiteLabel s)=.inl p := by
    change expandName («D».name (upperSiteLabel s))=_
    rw [named]; rfl
  apply oldOptionalMask_zero_at_donor (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) i s x
  · change i∈siteTurnoff (retainedPointStar pos) tag s
    simpa [siteTurnoff,tag,old,boundedOldTag,retainedPointStar] using inc
  · simpa [oldDonorSelectors,old,usesOldDonor] using full

private theorem optional_mask_kills_flag (sf : OldLine n → M → ℝ) (ds : Site → M → ℝ)
    (s : Site) (j : Edge (oldIncidence pos)) (owner : retainedTerminalTarget «D» s=(flagPayer «D» j).castSucc)
    (x : M) (full : ds s x=1) :
    nativeOptionalMask «D» sf ds j.val.1 x=0 := by
  let ren := «D».name.trans expandName
  let tag (u : Site) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel u))
  have named : «D».name (upperSiteLabel s)=.inl (.inr (.inl j)) := by
    rw [show upperSiteLabel s=(flagPayer «D» j).castSucc from owner,flagPayer_cast,«D».name.apply_symm_apply]
  have old : ren (upperSiteLabel s)=.inr (.inl j) := by
    change expandName («D».name (upperSiteLabel s))=_
    rw [named]; rfl
  apply oldOptionalMask_zero_at_donor (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) j.val.1 s x
  · simp [siteTurnoff,tag,old,boundedOldTag]
  · simpa [oldDonorSelectors,old,usesOldDonor] using full

/-- The two actual optional masks force every selector contributing to
the named point and both named flags to have finished its inner
transition. The same directed triple as in the physical invoice is used. -/
private theorem old_pair_full_inner_strength
    (sf : OldLine n → M → ℝ) (ds σ : Site → M → ℝ)
    (nested : ∀ s, tsupport (σ s) ⊆ interior {x | ds s x=1})
    (j : DistinctOldPair (OldLine n)) (x : M)
    (left : nativeOptionalMask «D» sf ds j.val.1 x≠0) (right : nativeOptionalMask «D» sf ds j.val.2 x≠0) :
    ∀ h : Fin 3, donorFraction σ upperSiteLabel (oldPairNames «D» j h).castSucc x=1 := by
  intro h
  apply fraction_full_of_off «D»
  intro s name
  by_contra nz
  have one : x ∈ {y | ds s y=1} := interior_subset (nested s (subset_tsupport _ nz))
  fin_cases h
  · exact left (optional_mask_kills_point «D» sf ds s _ j.val.1
      (retainedPairLeft (oldRetainedLines n pos) j).property name x one)
  · exact left (optional_mask_kills_flag «D» sf ds s (retainedPairLeft (oldRetainedLines n pos) j) name x one)
  · exact right (optional_mask_kills_flag «D» sf ds s (retainedPairRight (oldRetainedLines n pos) j) name x one)

private theorem pair_invoice_data {Reg Lab : Type*} {d : ℕ} (p : MainPacket Reg Lab n d N)
    (size : Lab × Fin d → Eu n → ℝ) (i j : MainPacket.Atom Lab) (ch : Fin 4) (x : Eu n)
    (active : p.amplitude size (.inl ((i,j),ch)) x ≠ 0) :
    p.eventRow (.inl ((i,j),ch)) ≠ 0 ∧ p.quadCoeff ((i,j),ch) x ≠ 0 := by
  classical
  have row : p.eventRow (.inl ((i,j),ch))≠0 := by
    intro hz
    exact active (by simp [MainPacket.amplitude,hz])
  exact ⟨row,by simpa only [MainPacket.amplitude,if_neg row] using active⟩

private theorem old_masks_of_invoice {Reg L : Type*} {q : ℕ} (p : MainPacket Reg L n q N)
    (i j : MainPacket.Atom L) (ch : Fin 4) (x : Eu n)
    (active : p.quadCoeff ((i,j),ch) x≠0) : p.mask i.1 x≠0 ∧ p.mask j.1 x≠0 := by
  constructor <;> intro hz <;> apply active <;>
    change ![(inner ℝ (p.atomCos i x) (p.atomCos j x)+inner ℝ (p.atomSin i x) (p.atomSin j x))/2,
      (inner ℝ (p.atomCos i x) (p.atomCos j x)-inner ℝ (p.atomSin i x) (p.atomSin j x))/2,
      (inner ℝ (p.atomSin i x) (p.atomCos j x)-inner ℝ (p.atomCos i x) (p.atomSin j x))/2,
      (inner ℝ (p.atomSin i x) (p.atomCos j x)+inner ℝ (p.atomCos i x) (p.atomSin j x))/2] ch=0 <;>
    fin_cases ch <;> simp [MainPacket.atomCos,MainPacket.atomSin,hz]

private theorem primary_slot_fraction (ds σ : Site → M → ℝ)
    (nested : ∀ s, tsupport (σ s) ⊆ interior {x | ds s x=1})
    (ψ : (g : Group) → SmoothPartitionOfUnity (Fin 2) (IM n) M ((R ds) g.1))
    (sub : ∀ g, (ψ g).IsSubordinate (goodCopy (fun s => tsupport (ds s)) upperSiteLabel «D».name g))
    (choices : MasterChoices n) (bank : Fin 2) (u v : Primary (count n)) (a b : OldHarmonic)
    (c : Fin 2) (x : M)
    (charge : primaryPairPartition bank u v c (fun bank j t => ψ (bank,.inr j) t x) ≠ 0) :
    let scheme := primaryPairFunding «D» choices bank u v a b c
    ∀ h : Fin scheme.count, donorFraction σ upperSiteLabel (scheme.name h).castSucc x=1 := by
  dsimp only
  have group (j : PairIndex (count n)) (nz : ψ (bank,.inr j) c x≠0) (t : Fin 3) :=
    inner_fraction_of_copy «D» σ ds nested _ (bank,.inr j) c (pairThreeNames_copyOf «D» bank j c t) x
      (sub (bank,.inr j) c (subset_tsupport _ nz))
  by_cases lt : u<v
  · rw [primaryPairFunding,dif_pos lt]
    exact group ⟨(u,v),lt⟩ (by simpa only [primaryPairPartition,dif_pos lt] using charge)
  by_cases gt : v<u
  · rw [primaryPairFunding,dif_neg lt,dif_pos gt]
    intro h
    exact group ⟨(v,u),gt⟩ (by simpa only [primaryPairPartition,dif_neg lt,dif_pos gt] using charge)
      (![0,2,1] h)
  rw [primaryPairFunding,dif_neg lt,dif_neg gt]
  exact fun h => Fin.elim0 h

/-- Only occupied payer slots need a fraction. Unused mixed pairs and
weak receivers have no such slot. For the old rows both masks must be
nonzero; for a paid copy its own protected partition is enough. -/
private theorem whole_invoice_inner_fraction {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (sf : OldLine n → M → ℝ) (d ds σ : Site → M → ℝ)
    (nested : ∀ s, tsupport (σ s) ⊆ interior {x | ds s x=1})
    (ψ : (g : Group) → SmoothPartitionOfUnity (Fin 2) (IM n) M ((R ds) g.1))
    (sub : ∀ g, (ψ g).IsSubordinate (goodCopy (fun s => tsupport (ds s)) upperSiteLabel «D».name g))
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (V : Ax → Fin (colors n) → ℝ)
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W)
    (base : SlowDebit.FourPartData Ord (OldLabel n) Ax (PublicMode n) Site (Eu n)) (inv : Eu n → M)
    (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N)
    (strength : Ax → Eu n → ℝ) (ε : ℝ) :
    let data := nativeSiteMenu «D» (withNativeResidualMasks «D» base sf ds inv) d inv C V
    let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
    let old := registeredResidualPairs «D» z G inv data.residual
    let pairs := registeredMasterPairs (four:=data) «D» choices G inv (fun a j c x => ψ (a,.inr j) c x) old
    let plan := attachFundedReceivers (L:=Label data) (N:=N) «D» pairs
      (fundedReceiverPlan (N:=N) (four:=data) «D» G inv ε (fun g c x => ψ g c x))
    let p := fundedCarriedMainPacket T data L id
    let size := receivingScale data (fun i y => fundedTerminalNamedAxis (L y) i) strength
    ∀ evt x, p.amplitude size evt x≠0 →
      ∀ c, plan.partition evt c x≠0 →
        ∀ h : Fin (plan.scheme evt c).count,
          donorFraction σ upperSiteLabel ((plan.scheme evt c).name h).castSucc (inv x)=1 := by
  classical
  intro data G old pairs plan p size evt x active

  cases evt with
  | inr o =>
    rcases o with ⟨⟨a,h⟩,tag⟩
    cases a with
    | inl i => exact fun _ _ slot => Fin.elim0 slot
    | inr a =>
      intro c charge slot
      exact inner_fraction_of_copy «D» σ ds nested _ (invoiceCopyGroup «D» a) c
        (receiverFiveNames_copyOf «D» a.2.1.val (invoicePrimary «D» a) c slot) _
        (sub _ c (subset_tsupport _ charge))
  | inl o =>
    rcases o with ⟨⟨⟨r,h⟩,s,k⟩,ch⟩
    cases r with
    | inl i =>
      cases s with
      | inr b => exact fun _ _ slot => Fin.elim0 slot
      | inl j =>
        have nz := (pair_invoice_data p size (.inl i,h) (.inl j,k) ch x active).2
        have masks := old_masks_of_invoice p (.inl i,h) (.inl j,k) ch x nz
        intro c _
        let Paid (w : Funding (Fin «D».beforePulse)) : Prop :=
          ∀ h : Fin w.count, donorFraction σ upperSiteLabel (w.name h).castSucc (inv x)=1
        change Paid (residualScheme «D» z i.val j.val (leftHarmonic h) (rightHarmonic k ch))
        unfold residualScheme
        split
        · exact fun q => Fin.elim0 q
        · rename_i same
          exact old_pair_full_inner_strength «D» sf ds σ nested ⟨(i.val,j.val),same⟩ (inv x) masks.1 masks.2
    | inr a =>
      cases s with
      | inl j => exact fun _ _ slot => Fin.elim0 slot
      | inr b =>
        intro c hc
        exact primary_slot_fraction «D» ds σ nested ψ sub choices a.2.2.1.val.1
          (invoicePrimary «D» a) (invoicePrimary «D» b) (leftHarmonic h) (rightHarmonic k ch) c (inv x) hc

section PairExit
variable {Ev Donor Copy : Type*} [Fintype Ev] [Fintype Donor] [Fintype Copy]

/-- A cancellation in a signed sum can remove a paid position. Every
position which survives still has a nonzero summand on its own named
copy, irrespective of the signs or repeated names. -/
private theorem donor_has_invoice (plan : CopyPlan Ev Donor Copy n) (amp carrier : Ev → Eu n → ℝ)
    (point : Eu n → Eu n) (j : Donor) (y : Eu n)
    (paid : plan.donor amp carrier point j y≠0) :
    ∃ e : plan.Entry, plan.payName e=j ∧ plan.partition e.1 e.2.1 (point y)≠0 ∧ amp e.1 (point y)≠0 := by
  classical
  by_contra none
  apply paid
  change (∑ e : plan.Entry, if plan.payName e=j then plan.slowCharge amp e (point y)*carrier e.1 y else 0)=0
  apply Finset.sum_eq_zero
  intro e _
  by_cases named : plan.payName e=j
  · rw [if_pos named]
    by_cases part : plan.partition e.1 e.2.1 (point y)=0
    · simp [CopyPlan.slowCharge,part]
    · have zero : amp e.1 (point y)=0 := by
        by_contra nz
        exact none ⟨e,named,part,nz⟩
      simp [CopyPlan.slowCharge,zero]
  · rw [if_neg named]

end PairExit


/-- The fraction is one on the full closed payer support in the
elected chart. This also covers unit strength, when the charged
strength by itself contains no information about the fraction. -/
theorem funded_payer_cutoff_on_support {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (sf : OldLine n → M → ℝ) (d ds σ : Site → M → ℝ)
    (outer : ∀ s, tsupport (d s) ⊆ interior {x | ds s x=1})
    (smooth : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (σ s))
    (layer : ∀ s, tsupport (d s) ⊆ interior {x | σ s x=1} ∧ tsupport (σ s) ⊆ interior {x | ds s x=1})
    (ψ : (g : Group) → SmoothPartitionOfUnity (Fin 2) (IM n) M
      (typeSites (fun s => tsupport (ds s)) upperSiteLabel (fundedReceiver «D».name) g.1))
    (sub : ∀ g, (ψ g).IsSubordinate (goodCopy (fun s => tsupport (ds s)) upperSiteLabel «D».name g))
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (ε : ℝ) (Φ : M → Ax → ℝ)
    (strength : ℝ) (pulseStrength : M → ℝ)
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W)
    (base : SlowDebit.FourPartData Ord (OldLabel n) Ax (PublicMode n) Site (Eu n))
    (e : OpenPartialHomeomorph M (Eu n))
    (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N) (physical : Eu n → Eu N) :
    let inv := (e.symm : Eu n → M)
    let V := restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code)
    let data := nativeSiteMenu «D» (withNativeResidualMasks «D» base sf ds inv) d inv C V
    let F := registeredTerminalFourier «D» T z raw inv
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw inv ε (fun g c x => ψ g c x) data
    ∀ (initial : Window (Register n) (Label data) (Fin «D».beforePulse) (Fin 2) n N N)
      (price : plan.Entry → ℝ) (width : plan.Entry → Installation.TerminalMetricBudget.Scale),
      let v := receiptCarriedWindow F data L id id (fun i => (fun x => Φ x i) ∘ inv)
        (fun i => payerHistoryStrength «D» σ strength pulseStrength i ∘ inv)
        physical {initial with C:=strength,plan:=plan,amplitudePrice:=price,amplitudeWidth:=width}
      MapsTo v.point v.domain e.target →
      ∀ j y, y ∈ v.domain ∩ tsupport (v.b j) →
        donorFraction σ upperSiteLabel j.castSucc (inv (v.point y))=1 := by
  classical
  intro inv V data F plan initial price width v chart j y hy
  let strengthAt (i : Ax) := payerHistoryStrength «D» σ strength pulseStrength i ∘ inv
  have invoice := whole_invoice_inner_fraction «D» z choices raw sf d ds σ
    (fun s => (layer s).2) ψ sub C V F base inv L strengthAt ε
  have aff : Continuous v.point := continuous_const.add (continuous_id.const_smul (v.scale:ℝ))
  have localInv : ContinuousAt inv (v.point y) :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (chart hy.1))
  let fraction := fun t => donorFraction σ upperSiteLabel j.castSucc (inv (v.point t))
  have cont : ContinuousAt fraction y :=
    (donorFraction_smooth σ smooth upperSiteLabel j.castSucc).continuous.continuousAt.comp
      (localInv.comp aff.continuousAt)
  by_contra neq
  have outside : ({(1:ℝ)}ᶜ : Set ℝ) ∈ 𝓝 (fraction y) :=
    (isClosed_singleton : IsClosed ({1} : Set ℝ)).isOpen_compl.mem_nhds neq
  have nearFraction : {t | fraction t≠1} ∈ 𝓝 y := cont.tendsto outside
  obtain ⟨t,off,paid⟩ := (mem_closure_iff_nhds.mp hy.2) _ nearFraction
  obtain ⟨entry,name,part,amp⟩ := donor_has_invoice v.plan (v.main.amplitude v.receiverSize)
    (fun evt => v.main.carrier evt v.center v.scale) v.point j t paid
  have full := invoice entry.1 (v.point t) amp entry.2.1 part entry.2.2
  change donorFraction σ upperSiteLabel (v.plan.payName entry).castSucc (inv (v.point t)) = 1 at full
  exact off (by simpa only [name,fraction] using full)

end Invoice

private local instance payerComplete {p : ℕ} (S : Submodule ℝ (Eu p)) : CompleteSpace S :=
  FiniteDimensional.complete ℝ S

section FrameIdentity
open Endpoint.InvoicePrimitives

private theorem recipe_window_of_field_eq {Reg Lab Donor Copy : Type*}
    {n d N q : ℕ} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    (w : Window Reg Lab Donor Copy n d N) (map : Eu n → Eu N)
    (f : OldFrame n N q) (payer : Donor → Fin q)
    (old : nativePosition map w.center w.scale = w.old)
    (phase : ∀ j, f.phase (payer j)=w.donorPhase j)
    (weight : ∀ j y, f.modelWeight w.C (payer j) y = w.donorStrength j y)
    (axis : ∀ j y, f.frame y (EuclideanSpace.basisFun (Fin q) ℝ (payer j))=w.donorColumn j y) :
    recipeMaterialWindow w map f payer = w := by
  have ph : (fun j => f.phase (payer j)) = w.donorPhase := funext phase
  have wt : (fun j y => f.modelWeight w.C (payer j) y) = w.donorStrength :=
    funext fun j => funext (weight j)
  have col : (fun j y => f.frame y (EuclideanSpace.basisFun (Fin q) ℝ (payer j))) = w.donorColumn :=
    funext fun j => funext (axis j)
  change {w with old := nativePosition map w.center w.scale, donorPhase := _, donorStrength := _, donorColumn := _} = w
  rw [old,ph,wt,col]

/-- A strength recipe reads the actual final state, even after the target
is reindexed by an isometry. The ordinary axes are read from the original
bank, not chosen separately for each observation. -/
theorem funded_carried_payer_window {n m k N p q d : ℕ} {M Rest Reg Lab Copy : Type*}
    [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
    [Fintype Lab] [Fintype Copy]
    (w : Window Reg Lab (Fin m) Copy n d p) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest))
    (base : Recipe M m k) (χ : Fin m → M → ℝ) (inv : Eu n → M)
    (targetIso : Eu N ≃ₗᵢ[ℝ] Eu p) (F : M → Eu N)
    (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,Eu n)) F x)
    (bank : InitialColumns M N m k) (same : recipeInitialColumns names F seed bank.weak = bank)
    (st : State M N) (carry : Carries (n:=n) F st) (accel : M → Eu N) :
    let data := strengthRecipe base χ w.C
    let physical := fun x => targetIso (st.F (inv x))
    let axes := fun y => targetIso.toLinearIsometry.comp (recipeCarriedAxes F seed st carry (inv (w.point y)))
    let frame := recipeTerminalFrame names data χ inv w.point axes (fun x => targetIso (accel x))
    nativePosition physical w.center w.scale = w.old →
    (∀ j, data.phase j ∘ inv = w.donorPhase j) →
    (∀ j y, data.amplitude j (inv (w.point y)) = w.donorStrength j y) →
    (∀ j y, targetIso (st.read (bank.measured j) (inv (w.point y))) = w.donorColumn j y) →
    recipeMaterialWindow w physical frame (fun j => names.symm (.inl j)) = w := by
  intro data physical axes frame old ph wt row
  have readout := recipeTerminalFrame_ordinary names base χ w.C inv w.point axes (fun x => targetIso (accel x))
  apply recipe_window_of_field_eq w physical frame (fun j => names.symm (.inl j)) old
  · intro j
    exact (readout j 0).2.1.trans (ph j)
  · intro j y
    exact (readout j y).2.2.trans (wt j y)
  · intro j y
    have measured := recipeCarriedAxes_measured names F seed bank.weak st carry j (inv (w.point y))
    rw [same] at measured
    exact (congrArg (fun v : Eu N => targetIso v) measured).trans (row j y)

open Installation.NativeCircleJets Installation.NativeCircleStage
  Installation.DonorGramJets Reference GlobalEmbedding.Paper.SymmetricSquareNorms

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM₀" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM₀) f

variable («D» : NativeInventory (𝓘(ℝ,CriticalEmbedding.E n)) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n → M → ℝ)
  (θ : Fin 2 → M → ℝ) (ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε : ℝ)

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "Rows" => Fin («D».beforePulse+1)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "Target" => CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff (𝓘(ℝ,CriticalEmbedding.E n)) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff (𝓘(ℝ,CriticalEmbedding.E n)) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv (𝓘(ℝ,CriticalEmbedding.E n)) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "mem₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "bound₄" => (fun i x => And.right ((And.left (And.right fields)) i x))
local notation "unit₄" => And.left (And.right (And.right (And.right (And.right fields))))

private abbrev innerPulseRecipe (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (ε strength : ℝ) (weight : Fin 4 → M → ℝ) :=
  strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
    (fun i => donorFraction σ target₀ i.castSucc) strength
local notation "data₁" => innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄

variable (radii : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : Installation.FiniteInstallationFamily.Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse, ProjectionDoor (n := n)
    ((realize (n := n)
      (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight)
      (actualGraphColumns
        (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) f u height h₀ hi door weak
        ((fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)))
      (Reference.referenceGraph u height h₀) radii slopes rp up) j).F
    ((realize (n := n)
      (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight)
      (actualGraphColumns
        (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) f u height h₀ hi door weak
        ((fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)))
      (Reference.referenceGraph u height h₀) radii slopes rp up) (j+1)).F)
local notation "endState" => states («D».beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "prior" => states «D».beforePulse
local notation "splitAt" => realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄ radii slopes rp up gap
local notation "fraction" => (fun i : Fin «D».beforePulse => donorFraction σ target₀ (Fin.castSucc i))

variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ (Fin ((2*n-1)-n))))
  (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := (𝓘(ℝ,CriticalEmbedding.E n))) (Reference.referenceGraph u height h₀) x)
  (basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] (normalSpace (I := (𝓘(ℝ,CriticalEmbedding.E n))) f) x)
  (same : recipeInitialColumns names (Reference.referenceGraph u height h₀) S
    (Installation.FiniteInstallationFamily.InitialColumns.weak
      (actualGraphColumns
        (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) f u height h₀ hi door weak
        ((fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)))) =
      (actualGraphColumns
        (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) f u height h₀ hi door weak
        ((fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x))))
  (horizontal : ∀ x (j : (Fin ((2*n-1)-n))), (S x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j))))).val =
    graphSplitReader (actualGraphSlope u height h₀ hi x) (horizontalPolarReader f u door x)
      (WithLp.toLp 2 ((0 : Eu («D».beforePulse+1)),
        basis x ((EuclideanSpace.basisFun (Fin ((2*n-1)-n)) ℝ) j))))
local notation "carried" => recipeCarriedAxes graph₀ S endState endCarry
local notation "pulseVector" => (fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*Installation.FiniteInstallationFamily.Recipe.pulsePhase data₁ x))

include same horizontal in
/-- The four fields inserted by the shape recipe are the literal
funded old map, named phase, reciprocal strength and carried axis.
An arbitrary fixed isometric reindexing includes the critical target's
actual block ordering. The native domain and observations may already
have been restricted to a positive chart core. -/
theorem funded_payer_window_is_recipe {p : ℕ} {Ord : Type*}
    (targetIso : Target ≃ₗᵢ[ℝ] Eu p) (inv : Model → M)
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) Model
      (fun x => Nrm (inv x)))
    (H : SlowDebit.FourPartData Ord (OldLabel n) Rows (PublicMode n)
      (RetainedSite n («D».beforePulse+1)) Model)
    (start : Window (Register n) (Label H) (Fin «D».beforePulse) (Fin 2) n p p)
    (V K : Set Model) :
    let L := fun x => targetIso.toLinearIsometry.comp (splitAt (inv x))
    let physical := fun x => targetIso (Installation.FiniteInstallationFamily.State.F endState (inv x))
    let v := jetWithNativeTangentLift (receiptCarriedWindow T H L id id
      (terminalHistoryPhase data₁ inv) (terminalHistoryStrength data₁ graphCols prior rp inv)
      physical {start with C:=strength})
    let w := workingShapeWindow v V K
    let F := recipeTerminalFrame names data₁ fraction inv w.point
      (fun y => targetIso.toLinearIsometry.comp (carried (inv (w.point y))))
      (fun x => targetIso (pulseVector x))
    recipeMaterialWindow w physical F (fun j => names.symm (.inl j)) = w := by
  intro L physical v w F
  apply funded_carried_payer_window w names
    (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
    fraction inv targetIso graph₀ S graphCols same endState endCarry pulseVector rfl
  · intro j
    change (data₁).phase j ∘ inv = terminalHistoryPhase data₁ inv j.castSucc
    simp only [terminalHistoryPhase, Fin.lastCases_castSucc]
  · intro j y
    change (data₁).amplitude j (inv (w.point y)) =
      terminalHistoryStrength data₁ graphCols prior rp inv j.castSucc (w.point y)
    simp only [terminalHistoryStrength, Fin.lastCases_castSucc, Function.comp_apply]
  · intro j y
    let x := inv (w.point y)
    have readout : (endState).read ((graphCols).measured j) x =
        splitAt x (WithLp.toLp 2 ((EuclideanSpace.basisFun Rows ℝ) j.castSucc,0)) := by
      rw [realizedTerminalSplit_apply,map_zero,add_zero,graphVerticalReader_basis]
      rfl
    exact congrArg (fun z : Target => targetIso z) readout

end FrameIdentity
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths