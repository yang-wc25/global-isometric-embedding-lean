import CriticalEmbedding.Endpoint.ElectedTerminalPayments
import CriticalEmbedding.Coefficients.OriginalPulseMarkedPacket

/-!
# The funded strength plateau and the actual terminal invoice

The retained old line uses the outer selector in its mask. The varying
inverse donor strength needs a separate inner selector: it must complete
its transition entirely where that outer mask already vanishes. The
integer rows, measuring inverse, site labels and copy partitions stay
on the original material election.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Function Set Filter Manifold Matrix MeasureTheory Bundle GlobalEmbedding.Paper
open Coefficients Coefficients.FlagStarRows Coefficients.Continuation Coefficients.DenseRewrittenFunding
open Coefficients.DirectedMasterFunding Coefficients.DenseFundedCharacters Incidence Incidence.OldRows Incidence.OldClassification
open Incidence.MasterGroup Incidence.FundedGraph Incidence.FundedInventory Incidence.FundedBaseline
open Incidence.SharpBaseline Incidence.PhysicalRegister Incidence.ActualCopies Incidence.DetectorElection
open Installation Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Convergence Convergence.Smoothing
open Installation.ElectedHarmonics Stress
open scoped Classical ContDiff Topology BigOperators AtlasParameterInstances

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

attribute [local instance] Coefficients.FlagStarRows.rewrittenPlaneFintype
  Coefficients.FlagStarRows.rewrittenFlagFintype
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

/-- One old point site with outer selector 1/2. Both actual formulas can
be read at that point, without hypotheses about a chosen Gram invoice. -/
theorem old_mask_midpoint_weight :
    let χ : Unit → Unit → ℝ := fun _ _ => 1/2
    let target : Unit → Fin 1 := fun _ => 0
    let star : Unit → Finset Unit := fun _ => Finset.univ
    let tag : Unit → Unit ⊕ Unit := fun _ => .inl ()
    oldOptionalMask star tag (fun _ _ => (0:ℝ)) χ () ()=1/2 ∧
      donorFraction χ target 0 ()=1/2 ∧
      physicalLeftMultiplier χ target 2 0 ()=3/4 ∧
      physicalDonorWeight χ target 2 0 ()=4/3 ∧
      (1/2:ℝ)*(2-physicalDonorWeight χ target 2 0 ())=1/3 := by
  norm_num [oldOptionalMask,siteTurnoff,donorFraction,physicalDonorWeight,physicalLeftMultiplier]

section Strength

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M]
  {pos : 0<n} («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)

/-- Buy the smooth strength transition strictly inside the outer
selector plateau. All old masks, native stress coefficients and all
copy exclusions retain their outer selector. Empty sites are allowed. -/
theorem exists_inner_strength_selectors
    (raw : «D».Inputs → M → ℝ) (w : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (K O : Site → Set M) (d ds : Site → M → ℝ)
    (floor : ℝ) (sites : InstalledRewrittenSites (I:=IM n) pos «D».name raw w ρ sf θ sw K O d ds floor) :
    ∃ σ : Site → M → ℝ,
      (∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (σ s) ∧ range (σ s) ⊆ Icc 0 1) ∧
      (∀ s, tsupport (d s) ⊆ interior {x | σ s x=1} ∧ tsupport (σ s) ⊆ interior {x | ds s x=1}) ∧
      ∀ t : Finset Site, (⋂ s∈t, tsupport (σ s))=∅ ↔ (⋂ s∈t, tsupport (d s))=∅ := by
  obtain ⟨menu,_,reg,pick⟩ := existsPreselectedIncidenceSiteCutoffs («D»:=Site) (M:=M) (IM n)
  let X (s : Site) := tsupport (d s)
  let U (s : Site) := interior {x | ds s x=1}
  obtain ⟨V,σ,hm,openV,_,plate,inc⟩ := pick X U
    (fun s => ⟨(isClosed_tsupport _).isCompact,isOpen_interior,sites.layout.selector_plateau s⟩)
  refine ⟨σ,fun s => ⟨(reg σ hm s).1,(reg σ hm s).2.1⟩,?_,inc⟩
  intro s
  exact ⟨(plate s).1,(plate s).2.1.trans (subset_closure.trans (openV s).2.2.1)⟩

private theorem fraction_full_of_off (σ : Site → M → ℝ) (i : Ax) (x : M)
    (off : ∀ s, retainedTerminalTarget «D» s=i → σ s x=0) :
    donorFraction σ upperSiteLabel i x=1 := by
  apply Finset.prod_eq_one
  intro s hs
  rw [off s (Finset.mem_filter.mp hs).2,sub_zero]

theorem physicalWeight_of_full_fraction (σ : Site → M → ℝ) (C : ℝ) (i : Ax) (x : M)
    (full : donorFraction σ upperSiteLabel i x=1) :
    physicalDonorWeight σ upperSiteLabel C i x=C := by
  simp [physicalDonorWeight,physicalLeftMultiplier,full,one_div]

/-- The already elected good-copy sets computed with the outer
selector also give a full *inner* strength at every named private
quintuple or triple slot, including the whole closed support. -/
theorem inner_fraction_of_copy (σ ds : Site → M → ℝ)
    (nested : ∀ s, tsupport (σ s) ⊆ interior {x | ds s x=1})
    (i : Ax) (group : DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n)))
    (b : Fin 2) (slot : copyOf («D».name i)=some (group,b)) (x : M)
    (good : x∈goodCopy (fun s => tsupport (ds s)) upperSiteLabel «D».name group b) :
    donorFraction σ upperSiteLabel i x=1 := by
  apply fraction_full_of_off «D»
  intro s hs
  by_contra nz
  have one := interior_subset (nested s (subset_tsupport _ nz))
  change ds s x = 1 at one
  exact good ⟨s,subset_tsupport _ (one.trans_ne one_ne_zero),by rw [show upperSiteLabel s=i from hs,slot]⟩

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
theorem old_pair_full_inner_strength
    (sf : OldLine n → M → ℝ) (ds σ : Site → M → ℝ)
    (nested : ∀ s, tsupport (σ s) ⊆ interior {x | ds s x=1})
    (j : DistinctOldPair (OldLine n)) (x : M)
    (left : nativeOptionalMask «D» sf ds j.val.1 x≠0) (right : nativeOptionalMask «D» sf ds j.val.2 x≠0) :
    ∀ h : Fin 3, donorFraction σ upperSiteLabel (oldPairNames «D» j h).castSucc x=1 := by
  intro h
  apply fraction_full_of_off «D»
  intro s name
  by_contra nz
  have one := interior_subset (nested s (subset_tsupport _ nz))
  change ds s x = 1 at one
  fin_cases h
  · exact left (optional_mask_kills_point «D» sf ds s _ j.val.1
      (retainedPairLeft (oldRetainedLines n pos) j).property name x one)
  · exact left (optional_mask_kills_flag «D» sf ds s (retainedPairLeft (oldRetainedLines n pos) j) name x one)
  · exact right (optional_mask_kills_flag «D» sf ds s (retainedPairRight (oldRetainedLines n pos) j) name x one)

end Strength

section Invoice

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
local notation "R" η:arg => typeSites (fun s => tsupport (η s)) upperSiteLabel (fundedReceiver «D».name)

private theorem old_masks_of_invoice {Reg L : Type*} {q : ℕ} (p : MainPacket Reg L n q N)
    (i j : MainPacket.Atom L) (ch : Fin 4) (x : Eu n)
    (active : p.quadCoeff ((i,j),ch) x≠0) : p.mask i.1 x≠0 ∧ p.mask j.1 x≠0 := by
  constructor <;> intro hz <;> apply active <;>
    change ![(inner ℝ (p.atomCos i x) (p.atomCos j x)+inner ℝ (p.atomSin i x) (p.atomSin j x))/2,
      (inner ℝ (p.atomCos i x) (p.atomCos j x)-inner ℝ (p.atomSin i x) (p.atomSin j x))/2,
      (inner ℝ (p.atomSin i x) (p.atomCos j x)-inner ℝ (p.atomCos i x) (p.atomSin j x))/2,
      (inner ℝ (p.atomSin i x) (p.atomCos j x)+inner ℝ (p.atomCos i x) (p.atomSin j x))/2] ch=0 <;>
    fin_cases ch <;> simp [MainPacket.atomCos,MainPacket.atomSin,hz]

private theorem copy_sum (ds : Site → M → ℝ)
    (ψ : (g : Group) → SmoothPartitionOfUnity (Fin 2) (IM n) M ((R ds) g.1))
    (g : Group) (x : M) (s : Site) (hx : x∈tsupport (ds s))
    (owner : fundedReceiver «D».name (retainedTerminalTarget «D» s)=g.1) :
    ∑ c : Fin 2, ψ g c x=1 := by
  have hr : x∈(R ds) g.1 := ⟨s,hx,owner⟩
  simpa only [finsum_eq_sum_of_fintype] using (ψ g).sum_eq_one hr

private theorem primary_copy_sum (ds : Site → M → ℝ)
    (ψ : (g : Group) → SmoothPartitionOfUnity (Fin 2) (IM n) M ((R ds) g.1))
    (bank : Fin 2) (u v : Primary (count n)) (s : Site) (x : M)
    (hx : x ∈ tsupport (ds s)) (owner : fundedReceiver «D».name (retainedTerminalTarget «D» s)=bank) :
    ∑ c : Fin 2, primaryPairPartition bank u v c (fun b j g => ψ (b,.inr j) g x)=1 := by
  by_cases lt : u<v
  · simpa only [primaryPairPartition,dif_pos lt] using
      copy_sum «D» ds ψ (bank,.inr ⟨(u,v),lt⟩) x s hx owner
  by_cases gt : v<u
  · simpa only [primaryPairPartition,dif_neg lt,dif_pos gt] using
      copy_sum «D» ds ψ (bank,.inr ⟨(v,u),gt⟩) x s hx owner
  simp [primaryPairPartition,lt,gt,Fin.sum_univ_two]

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

variable {Ord : Type*} {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- On an actual nonzero event the copy partition sums to one. Each
individual paying name of each charged copy has full inner fraction.
The two occurrences of a master can have different material sites
and can appear in either order. -/
theorem whole_invoice_inner_fraction {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (sf : OldLine n → M → ℝ) (d ds σ : Site → M → ℝ)
    (outer : ∀ s, tsupport (d s) ⊆ interior {x | ds s x=1})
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
    let plan := attachFundedReceivers «D» pairs
      (fundedReceiverPlan (N:=N) (four:=data) «D» G inv ε (fun g c x => ψ g c x))
    let p := carriedMainPacket T data L id
    let size := receivingScale data (fun i y => terminalNamedAxis (L y) i) strength
    ∀ evt x, p.amplitude size evt x≠0 →
      (∑ c, plan.partition evt c x)=1 ∧ ∀ c, plan.partition evt c x≠0 →
        ∀ h : Fin (plan.scheme evt c).count,
          donorFraction σ upperSiteLabel ((plan.scheme evt c).name h).castSucc (inv x)=1 := by
  classical
  intro data G old pairs plan p size evt x active
  have onOuter (s : Site) (hx : inv x∈tsupport (d s)) : inv x∈tsupport (ds s) := by
    have one := interior_subset (outer s hx)
    change ds s (inv x) = 1 at one
    exact subset_tsupport _ (one.trans_ne one_ne_zero)
  cases evt with
  | inr o =>
    obtain ⟨a,rfl,_,_,hx⟩ := nonzero_receiver_invoice «D» T (withNativeResidualMasks «D» base sf ds inv) d inv C V
      L strength o x active
    refine ⟨copy_sum «D» ds ψ (invoiceCopyGroup «D» a) _ a.2.1.val (onOuter _ hx) rfl,?_⟩
    intro c charge h
    exact inner_fraction_of_copy «D» σ ds nested _ (invoiceCopyGroup «D» a) c
      (receiverFiveNames_copyOf «D» a.2.1.val (invoicePrimary «D» a) c h) _
      (sub _ c (subset_tsupport _ charge))
  | inl o =>
    rcases o with ⟨⟨⟨r,h⟩,s,k⟩,ch⟩
    have nz := (pair_invoice_data p size (r,h) (s,k) ch x active).2
    cases r with
    | inl i =>
      cases s with
      | inr b => exact (nz (mixed_pair_invoices_zero T data L id i b h k ch x).1).elim
      | inl j =>
        have masks := old_masks_of_invoice p (.inl i,h) (.inl j,k) ch x nz
        constructor
        · change (∑ c : Fin 2, if c=0 then (1:ℝ) else 0)=1
          simp [Fin.sum_univ_two]
        · intro c _
          change ∀ q : Fin (residualScheme «D» z i.val j.val (leftHarmonic h) (rightHarmonic k ch)).count,
            donorFraction σ upperSiteLabel
              ((residualScheme «D» z i.val j.val (leftHarmonic h) (rightHarmonic k ch)).name q).castSucc (inv x) = 1
          by_cases same : i.val=j.val
          · rw [residualScheme,dif_pos same]
            exact fun q => Fin.elim0 q
          · rw [residualScheme,dif_neg same]
            exact old_pair_full_inner_strength «D» sf ds σ nested ⟨(i.val,j.val),same⟩ (inv x) masks.1 masks.2
    | inr a =>
      cases s with
      | inl j => exact (nz (mixed_pair_invoices_zero T data L id j a k h ch x).2).elim
      | inr b =>
        obtain ⟨_,_,_,da,_,ca,_⟩ := active_master_pair T data L id a b h k ch x nz
        have mark := (retained_site_of_fromCode «D» (withNativeResidualMasks «D» base sf ds inv)
          (fun s => d s ∘ inv) C V _ _).mp a.2.1.property
        have own : fundedReceiver «D».name a.1.val=a.2.2.1.val.1 := by
          by_contra off
          exact ca (by simp [data,nativeSiteMenu,SiteCodeMenu.fromCode,SiteCodeMenu.bind,off])
        refine ⟨primary_copy_sum «D» ds ψ _ _ _ a.2.1.val (inv x)
          (onOuter _ (subset_tsupport _ da)) ((congrArg (fundedReceiver «D».name) mark).trans own),?_⟩
        intro c hc
        exact primary_slot_fraction «D» ds σ nested ψ sub choices a.2.2.1.val.1
          (invoicePrimary «D» a) (invoicePrimary «D» b) (leftHarmonic h) (rightHarmonic k ch) c (inv x) hc

end Invoice

section ClosedPayment

variable {n : ℕ} {Ev Donor Copy : Type*} [Fintype Ev] [Fintype Donor] [Fintype Copy]

/-- A cancellation in a signed sum can remove a paid position. Every
position which survives still has a nonzero summand on its own named
copy, irrespective of the signs or repeated names. -/
theorem donor_has_invoice (plan : CopyPlan Ev Donor Copy n) (amp carrier : Ev → Eu n → ℝ)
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

private theorem on_closed_support {X : Type*} [TopologicalSpace X] (f a : X → ℝ)
    (v : ℝ) (x : X) (cx : ContinuousAt f x) (hx : x∈tsupport a)
    (h : ∀ u, a u≠0 → f u=v) : f x=v := by
  by_contra diff
  have outside : ({v}ᶜ : Set ℝ)∈𝓝 (f x) :=
    (isClosed_singleton : IsClosed ({v} : Set ℝ)).isOpen_compl.mem_nhds diff
  have «near» : {u | f u≠v}∈𝓝 x := cx.tendsto outside
  obtain ⟨u,hu,ha⟩ := (mem_closure_iff_nhds.mp hx) _ «near»
  exact hu (h u ha)

end ClosedPayment

universe uPay uOrd uFiber

section ChartPayment

variable {n N : ℕ} {M : Type uPay} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable {Ord : Type uOrd} {W : EuclideanSpace ℝ (Fin n) → Type uFiber}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- The old pulse keeps its actual radial amplitude. Only earlier
ordinary axes use the paid inverse strength. -/
def paidHistoryStrength (σ : Site → M → ℝ) (C : ℝ) (pulse : M → ℝ) (i : Ax) : M → ℝ :=
  Fin.lastCases pulse (fun j : Fin «D».beforePulse => physicalDonorWeight σ upperSiteLabel C j.castSucc) i

/-- The actual copy plan on the site-coded table. It accepts the
material field and the already restored integer, including all
old pairs, unordered private triples and receiver quintuples. -/
abbrev nativeInvoicePlan {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (raw : «D».Inputs → M → ℝ) (inv : Eu n → M) (ε : ℝ) (ψ : Group → Fin 2 → M → ℝ)
    (data : SlowDebit.FourPartData Ord (OldLabel n) Ax (PublicMode n) Site (Eu n)) :=
  let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
  let old := registeredResidualPairs «D» z G inv data.residual
  let pairs := registeredMasterPairs (four:=data) «D» m G inv (fun bank j => ψ (bank,.inr j)) old
  attachFundedReceivers «D» pairs (fundedReceiverPlan (N:=N) (four:=data) «D» G inv ε ψ)

/-- Four payment fields of one physical window. Its row derivatives,
closed-support orthogonality, partition identity and on-support old
strength all use the same actual packet. The fourth property pays
each signed donor in the complete sum, including at every transition
of every other donor. The scalar radius and chart can be chosen late. -/
theorem native_payment_validity {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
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
    (firsts : WholePaymentFirsts.{uPay,uOrd,uFiber} «D» z choices raw sf d ds C code (fun g c x => ψ g c x) ε Φ)
    (strength : ℝ) (pulseStrength : M → ℝ)
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W)
    (base : SlowDebit.FourPartData Ord (OldLabel n) Ax (PublicMode n) Site (Eu n))
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N) (physical : Eu n → Eu N) :
    let inv := (e.symm : Eu n → M)
    let V := restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code)
    let data := nativeSiteMenu «D» (withNativeResidualMasks «D» base sf ds inv) d inv C V
    let F := registeredTerminalFourier «D» T z raw inv
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw inv ε (fun g c x => ψ g c x) data
    ∀ (initial : Window (Register n) (Label data) (Fin «D».beforePulse) (Fin 2) n N N)
      (price : plan.Entry → ℝ) (width : plan.Entry → Installation.TerminalMetricBudget.Scale),
      let v := carriedTerminalWindow F data L id id (fun i => (fun x => Φ x i) ∘ inv)
        (fun i => paidHistoryStrength «D» σ strength pulseStrength i ∘ inv)
        physical {initial with C:=strength,plan:=plan,amplitudePrice:=price,amplitudeWidth:=width}
      MapsTo v.point v.domain e.target →
      (∀ y∈v.domain, ∀ i j, y∈tsupport (v.main.mask i ∘ v.point) → y∈tsupport (v.b j) →
        ∀ u, inner ℝ (v.main.transport i (v.point y) u) (v.donorColumn j y)=0) ∧
      (∀ evt y, y∈v.domain → v.main.amplitude v.receiverSize evt (v.point y)≠0 →
        ∑ c, v.plan.partition evt c (v.point y)=1) ∧
      (∀ evt c y, y∈v.domain → v.plan.partition evt c (v.point y)*v.main.amplitude v.receiverSize evt (v.point y)≠0 →
        (v.plan.scheme evt c).Firsts (fun j => v.donorFirst j (v.point y))
          (v.main.firstLeft v.receiverFirst evt (v.point y)) (v.main.firstRight v.receiverFirst evt (v.point y))
          (v.main.angularFirst evt (v.point y)) (v.plan.shiftFirst evt c (v.point y))
          (v.plan.baseFirst evt c (v.point y)) (v.plan.stepFirst evt c (v.point y))) ∧
      (∀ j y, y∈v.domain → v.b j y*(v.C-v.donorStrength j y)=0) := by
  classical
  intro inv V data F plan initial price width v chart
  let strengthAt (i : Ax) := paidHistoryStrength «D» σ strength pulseStrength i ∘ inv
  have invoice := whole_invoice_inner_fraction «D» z choices raw sf d ds σ outer (fun s => (layer s).2)
    ψ sub C V F base inv L strengthAt ε
  have pointCont : Continuous v.point := by
    change Continuous (fun y : Eu n => v.center + (v.scale : ℝ) • y)
    exact continuous_const.add (continuous_id.const_smul (v.scale : ℝ))
  have fractionAt (i : Ax) (y : Eu n) (hy : y∈v.domain) :
      ContinuousAt (fun t => donorFraction σ upperSiteLabel i (inv (v.point t))) y := by
    have localInv : ContinuousAt inv (v.point y) :=
      e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (chart hy))
    exact (donorFraction_smooth σ smooth upperSiteLabel i).continuous.continuousAt.comp
      (localInv.comp pointCont.continuousAt)
  have onDonor (j : Fin «D».beforePulse) (y : Eu n) (hy : y∈v.domain) (paid : y∈tsupport (v.b j)) :
      donorFraction σ upperSiteLabel j.castSucc (inv (v.point y))=1 := by
    apply on_closed_support _ (v.b j) 1 y (fractionAt _ y hy) paid
    intro u hu
    obtain ⟨entry,name,part,amp⟩ := donor_has_invoice v.plan (v.main.amplitude v.receiverSize)
      (fun evt => v.main.carrier evt v.center v.scale) v.point j u hu
    have h := (invoice entry.1 (v.point u) amp).2 entry.2.1 part entry.2.2
    change donorFraction σ upperSiteLabel (v.plan.payName entry).castSucc (inv (v.point u))=1 at h
    simpa only [name] using h
  refine ⟨?_,?_,?_,?_⟩
  · intro y hy i j mark paid u
    cases i with
    | inl r =>
      exact terminalWeak_named (L (v.point y)) ((terminalWeakReader (L (v.point y))).toContinuousLinearMap.adjoint u) _
    | inr a =>
      have owner := (retained_site_of_fromCode «D» (withNativeResidualMasks «D» base sf ds inv)
        (fun s => d s ∘ inv) C V _ _).mp a.2.1.property
      have off : donorFraction σ upperSiteLabel a.1.val (inv (v.point y))=0 := by
        apply on_closed_support _ (v.main.mask (.inr a) ∘ v.point) 0 y (fractionAt _ y hy) mark
        intro q nonzero
        have «on» := interior_subset ((layer a.2.1.val).1 (subset_tsupport _ nonzero))
        change σ a.2.1.val (inv (v.point q)) = 1 at «on»
        exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ a.2.1.val,owner⟩) (by rw [«on»,sub_self])
      have different : a.1.val≠j.castSucc := by
        intro same
        rw [same,onDonor j y hy paid] at off
        exact one_ne_zero off
      change inner ℝ ((inner ℝ (terminalNamedAxis (L (v.point y)) a.1.val) u) •
        terminalNamedAxis (L (v.point y)) a.1.val) (terminalNamedAxis (L (v.point y)) j.castSucc)=0
      rw [real_inner_smul_left,terminalNamedAxis_inner,if_neg different,mul_zero]
  · exact fun evt y _ amp => (invoice evt (v.point y) amp).1
  · intro evt c y hy
    exact firsts T base L strengthAt e he physical {initial with C:=strength} price width y hy (chart hy) evt c
  · intro j y hy
    by_cases paid : v.b j y=0
    · rw [paid,zero_mul]
    · have frac := onDonor j y hy (subset_tsupport _ paid)
      have same : v.donorStrength j y=strength := by
        change paidHistoryStrength «D» σ strength pulseStrength j.castSucc (inv (v.point y))=strength
        simpa only [paidHistoryStrength,Fin.lastCases_castSucc] using
          physicalWeight_of_full_fraction «D» σ strength j.castSucc _ frac
      rw [same,show v.C=strength from rfl,sub_self,mul_zero]

end ChartPayment

section PhysicalFields

variable {n : ℕ} {M : Type uPay} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos) {Nmin : Fin 2 → ℕ} {f : M → ReferenceAmbient n}
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

/-- Global fields of the repaired physical packet, on the original
signed measuring inverse. The reciprocal and the debit use the inner
strength mask. The registered rows, ordinary phases and old angular
mask keep the original outer selector. -/
def InnerTerminalFields (z : NativeInteger n pos Nmin) (m : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds σ : Site → M → ℝ)
    (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (seed : UnitReferenceSeed (E:=Eu n) f) (a : NormalCoefficientParameters n) : Prop :=
  ∀ strength : ℝ, 1≤strength → ∀ (pulse : M → Icc lo hi) (ord : Fin «D».beforePulse → ℝ)
      (rp rt : ℝ) (pulseAmp pulseEnergy : M → ℝ),
    let weight (i : Fin «D».beforePulse) := physicalDonorWeight σ upperSiteLabel strength i.castSucc
    let T := nativeFourierTable «D» raw z seed (id : M → M)
    let H := nativeSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ord rp rt weight pulseAmp pulseEnergy
    let P := terminalSpray seed (id : M → M) pulse a
    let T' := {T with cosAccel:=fun j x => pairCos (P j x),sinAccel:=fun j x => pairSin (P j x)}
    (∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (H.ordinaryWeight i)) ∧
    (∀ s, ∀ x∈tsupport (d s), physicalDonorWeight σ upperSiteLabel strength (upperSiteLabel s) x=1) ∧
    (∀ i x, |(physicalDonorWeight σ upperSiteLabel strength i x)⁻¹-(1-donorFraction σ upperSiteLabel i x)|≤1/strength) ∧
    (∀ i x, physicalLeftMultiplier σ upperSiteLabel strength i.castSucc x*H.ordinaryWeight i x=1) ∧
    (∀ i x, 3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range ∧
      (1/2:ℝ)*(∑ k : Fin 2, (‖T'.cosAccel i x k‖^2+‖T'.sinAccel i x k‖^2)/
        (TerminalFourierData.harmonicOrder k : ℝ)^2)=1) ∧
    T.RowSeparation H ∧ T.install H=H ∧ T'.install H=H ∧
    ∀ amp x (v w : TangentSpace (IM n) x), H.family amp x v w=T'.meanValue H amp x v w

/-- Rebuild the debit with the new strength and prove its Fourier
identity from the originally elected integer candidate. Slice rank
and normalization depend on the common reference normal, so they
are read from the same normal parameter on the original interval. -/
theorem innerTerminalFields_of_candidate (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (Cdrop : ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (b : Module.Basis (Fin n) ℝ (Eu n))
    (g : ContMDiffRiemannianMetric (IM n) ∞ (Eu n) (TangentSpace (IM n) : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (d ds σ : Site → M → ℝ)
    (smooth : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (σ s) ∧ range (σ s) ⊆ Icc 0 1)
    (marked : ∀ s, tsupport (d s) ⊆ interior {x | σ s x=1})
    (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (seed : UnitReferenceSeed (E:=Eu n) f) (a : NormalCoefficientParameters n)
    (cand : NativeFourierCandidate «D» Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code z m)
    (previous : TerminalFieldsAt «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) z m ρ sf θ d ds
      lo hi δ C code seed a ε) :
    InnerTerminalFields «D» z m (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) ρ sf θ d ds σ
      lo hi ε δ C code seed a := by
  intro strength hC pulse ord rp rt pulseAmp pulseEnergy weight T H P T'
  have positive : 0<strength := lt_of_lt_of_le zero_lt_one hC
  have prior := previous strength hC pulse ord rp rt pulseAmp pulseEnergy
  obtain ⟨sep,installed,alls⟩ := NativeFourierCandidate.reference_fourier_mean «D» z seed Cdrop f₀ t b g ρ sf θ sw d ds
    lo hi C code m cand ε δ ord rp rt weight pulseAmp pulseEnergy
  obtain ⟨deformed,mean⟩ := alls a pulse
  refine ⟨fun i => physicalDonorWeight_smooth σ (fun s => (smooth s).1) (fun s => (smooth s).2)
      upperSiteLabel positive i.castSucc,?_,inverse_physicalDonorWeight_uniform σ (fun s => (smooth s).2)
      upperSiteLabel positive,fun i => multiplier_times_weight σ (fun s => (smooth s).2)
      upperSiteLabel positive i.castSucc,prior.2.2.2.2.1,sep,installed,deformed,mean⟩
  intro s x hx
  have plateau := interior_subset (marked s hx)
  exact physicalDonorWeight_on_mark σ upperSiteLabel strength s x plateau

/-- On the actual native chart the inverse selected for an ordinary
invoice is the inverse appearing in its four-part metric debit. The
pulse slot instead reads the late pulse norm from the physical history. -/
theorem paidHistory_reads_nativeDebit (z : NativeInteger n pos Nmin) (m : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds σ : Site → M → ℝ)
    (ε δ strength : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (ord : Fin «D».beforePulse → ℝ) (rp rt : ℝ) (pulseAmp pulseEnergy pulseStrength : M → ℝ)
    (inv : Eu n → M) :
    let H := nativeSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ord rp rt
      (fun i => physicalDonorWeight σ upperSiteLabel strength i.castSucc) pulseAmp pulseEnergy
    let H' := chartTerminalDebit H inv
    (∀ i : Fin «D».beforePulse, paidHistoryStrength «D» σ strength pulseStrength i.castSucc ∘ inv=H'.ordinaryWeight i) ∧
    paidHistoryStrength «D» σ strength pulseStrength (Fin.last «D».beforePulse) ∘ inv=pulseStrength ∘ inv ∧
    nativeSiteMenu «D» (withNativeResidualMasks «D» H' sf ds inv) d inv C
      (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))=H' := by
  intro H H'
  refine ⟨?_,?_,rfl⟩
  · intro i
    simp only [paidHistoryStrength,Fin.lastCases_castSucc,H',H,chartTerminalDebit,nativeSlowDebit]
  · simp [paidHistoryStrength]

/-- Both physical invariants refer to the actual carried packet of the
reference-normal slice. The same phase family, chart, pulse and every
registered copy are used by all four fields. -/
def InnerPhysicalPayment (z : NativeInteger n pos Nmin) (m : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds σ : Site → M → ℝ)
    (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (ψ : Group → Fin 2 → M → ℝ) (seed : UnitReferenceSeed (E:=Eu n) f) (a : NormalCoefficientParameters n) : Prop :=
  ∀ (strength : ℝ) (pulse : M → Icc lo hi) (ord : Fin «D».beforePulse → ℝ)
    (rp rt : ℝ) (pulseAmp pulseEnergy pulseStrength : M → ℝ)
    (e : OpenPartialHomeomorph M (Eu n)), e∈IsManifold.maximalAtlas (IM n) ∞ M →
    let inv := (e.symm : Eu n → M)
    let row (x : M) (i : Ax) := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
    let Φ := solvedScalarFamily (nativeMeasuring «D») ds row ε
    let H := nativeSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ord rp rt
      (fun i => physicalDonorWeight σ upperSiteLabel strength i.castSucc) pulseAmp pulseEnergy
    let H' := chartTerminalDebit H inv
    let T := paidNativeFourier «D» raw z seed inv (pulse ∘ inv) a
    let plan := nativeInvoicePlan (N:=criticalDim n) «D» z m raw inv ε ψ H'
    ∀ (L : ∀ x : Eu n, WithLp 2 ((Eu («D».beforePulse+1)) × normalSpace (I:=IM n) f (inv x)) →ₗᵢ[ℝ] Eu (criticalDim n))
      (physical : Eu n → Eu (criticalDim n))
      (initial : Window (Register n) (Label H') (Fin «D».beforePulse) (Fin 2) n (criticalDim n) (criticalDim n))
      (price : plan.Entry → ℝ) (width : plan.Entry → Installation.TerminalMetricBudget.Scale),
      let v := carriedTerminalWindow T H' L id id (fun i => (fun x => Φ x i) ∘ inv)
        (fun i => paidHistoryStrength «D» σ strength pulseStrength i ∘ inv) physical
        {initial with C:=strength,plan:=plan,amplitudePrice:=price,amplitudeWidth:=width}
      MapsTo v.point v.domain e.target →
      (∀ y∈v.domain, ∀ i j, y∈tsupport (v.main.mask i ∘ v.point) → y∈tsupport (v.b j) →
        ∀ u, inner ℝ (v.main.transport i (v.point y) u) (v.donorColumn j y)=0) ∧
      (∀ evt y, y∈v.domain → v.main.amplitude v.receiverSize evt (v.point y)≠0 →
        ∑ c, v.plan.partition evt c (v.point y)=1) ∧
      (∀ evt c y, y∈v.domain → v.plan.partition evt c (v.point y)*v.main.amplitude v.receiverSize evt (v.point y)≠0 →
        (v.plan.scheme evt c).Firsts (fun j => v.donorFirst j (v.point y))
          (v.main.firstLeft v.receiverFirst evt (v.point y)) (v.main.firstRight v.receiverFirst evt (v.point y))
          (v.main.angularFirst evt (v.point y)) (v.plan.shiftFirst evt c (v.point y))
          (v.plan.baseFirst evt c (v.point y)) (v.plan.stepFirst evt c (v.point y))) ∧
      (∀ j y, y∈v.domain → v.b j y*(v.C-v.donorStrength j y)=0)

/-- Choose the physical strength mask from the original donor supports
before any upper limit on the coupling, normal parameter, chart, pulse
history or price. The material candidate still uses its original
measuring inverse and optional masks. Every later tolerance receives
the four physical invoice fields and the new debit identity on the
same original eigenframe and restored integer window. -/
theorem elected_inner_physical_payment (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (f₀ : «D».Inputs → M → ℝ) (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (b : Module.Basis (Fin n) ℝ (Eu n))
    (g : ContMDiffRiemannianMetric (IM n) ∞ (Eu n) (TangentSpace (IM n) : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (K O : Site → Set M) (d ds : Site → M → ℝ)
    (w : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) (floor lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (seed : UnitReferenceSeed (E:=Eu n) f) (r : ℝ)
    (sites : InstalledRewrittenSites (I:=IM n) pos «D».name (affineGlobalField «D».atlas f₀ («D».jetCoordinates t))
      w ρ sf θ sw K O d ds floor)
    (cand : NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lo hi C code z m)
    (window : ElectedPaymentWindow.{uPay,0,0} «D» seed r (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) z m
      ρ sf θ d ds b g lo hi δ C code) :
    let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    ∃ σ : Site → M → ℝ, (∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (σ s) ∧ range (σ s) ⊆ Icc 0 1) ∧
      (∀ s, tsupport (d s)⊆interior {x | σ s x=1} ∧ tsupport (σ s)⊆interior {x | ds s x=1}) ∧
      (∀ l : Finset Site, (⋂ s∈l, tsupport (σ s))=∅ ↔ (⋂ s∈l, tsupport (d s))=∅) ∧
      ∃ ψ : (j : Group) → SmoothPartitionOfUnity (Fin 2) (IM n) M
        (typeSites (fun s => tsupport (ds s)) upperSiteLabel (fundedReceiver «D».name) j.1),
      ∃ e κ : ℝ, 0<e ∧ 0<κ ∧ ∀ ε∈Ioc 0 e,
        NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε κ ∧
        PaidAngularFrames «D» seed r raw z m ρ sf θ d ds b lo hi δ C code ε ∧
        ∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r,
          InnerTerminalFields «D» z m raw ρ sf θ d ds σ lo hi ε δ C code seed a ∧
          InnerPhysicalPayment «D» z m raw ρ sf θ d ds σ lo hi ε δ C code (fun j c x => ψ j c x) seed a := by
  intro raw
  obtain ⟨σ,reg,nested,inc⟩ := exists_inner_strength_selectors «D» raw w ρ sf θ sw K O d ds floor sites
  obtain ⟨ψ,sub,_,_,e,κ,he,hκ,_,_,_,_,_,paid⟩ := window
  refine ⟨σ,reg,nested,inc,ψ,e,κ,he,hκ,?_⟩
  intro ε hε
  obtain ⟨firsts,geom,_,previous,mixed⟩ := paid ε hε
  refine ⟨geom,mixed,?_⟩
  intro a ha
  refine ⟨innerTerminalFields_of_candidate «D» z m 35 f₀ t b g ρ sf θ sw d ds σ reg (fun s => (nested s).1)
    lo hi ε δ C code seed a cand (previous a ha),?_⟩
  intro strength pulse ord rp rt pulseAmp pulseEnergy pulseStrength e he inv row Φ H H' T plan L physical initial price width
  exact native_payment_validity «D» z m raw sf d ds σ sites.layout.selector_plateau (fun s => (reg s).1)
    nested ψ sub C code ε Φ (@firsts) strength pulseStrength T H' e he L physical initial price width

end PhysicalFields

section Installation

open Coefficients.NativeStress Installation.TerminalShapeBudget

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos) {Nmin : Fin 2 → ℕ}
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)

/-- The original installed recipe supplies the pulse, weights and
measuring phases. Its ordinary strength now reads the aggregate
product of the selected inner switches on this particular name. -/
def innerPulseRecipe {k : ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (ds σ : Site → M → ℝ)
    (ε strength : ℝ) (weight : Fin k → M → ℝ) : Recipe M «D».beforePulse k :=
  strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
    (fun i => donorFraction σ upperSiteLabel i.castSucc) strength

theorem innerPulseRecipe_readings {k : ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (ds σ : Site → M → ℝ)
    (rangeσ : ∀ s, range (σ s) ⊆ Icc 0 1) (ε strength : ℝ) (weight : Fin k → M → ℝ) :
    let data := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
    let row (x : M) (i : Ax) := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
    let Φ := solvedScalarFamily (nativeMeasuring «D») ds row ε
    (∀ (i : Fin «D».beforePulse) x, donorFraction σ upperSiteLabel i.castSucc x∈Icc (0:ℝ) 1) ∧
    (∀ i, data.amplitude i=physicalDonorWeight σ upperSiteLabel strength i.castSucc) ∧
    (∀ i x, data.phase i x=Φ x i.castSucc) ∧ (∀ x, data.pulsePhase x=Φ x (Fin.last «D».beforePulse)) ∧
    data.pulseAmplitude=(fun _ => 1) ∧ data.weight=weight := by
  intro data row Φ
  exact ⟨fun i x => donorFraction_range σ rangeσ upperSiteLabel i.castSucc x,
    fun _ => rfl,fun _ _ => rfl,fun _ => rfl,rfl,rfl⟩

/-- The complete initial-column proof only uses the residual weights,
the shared ordered axes and the fixed initial immersion. No projection
door is transferred between two unequal histories. -/
theorem innerPulseRecipe_valid {N k : ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (ds σ : Site → M → ℝ)
    (ε strength : ℝ) (weight : Fin k → M → ℝ) (cols : InitialColumns M N «D».beforePulse k) (F : M → Eu N)
    (v : cols.Valid (n:=n) (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) F) :
    cols.Valid (n:=n) (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) F :=
  ⟨v.measured_mem,v.spare_mem,v.weak_mem,v.measured_inner,v.spare_inner,v.measured_spare,
    v.weight_abs,v.spare_weak,v.measured_weak,v.weak_inner⟩

/-- One multiplier acts identically on every active master term, also
when several distinct sites with the same target contribute to it. -/
theorem innerMultiplier_siteAmplitude (d σ : Site → M → ℝ)
    (marked : ∀ s, tsupport (d s) ⊆ interior {x | σ s x=1}) (strength : ℝ) (i : Ax) (x : M) :
    physicalLeftMultiplier σ upperSiteLabel strength i x*siteAmplitude upperSiteLabel d i x =
      siteAmplitude upperSiteLabel d i x := by
  classical
  unfold siteAmplitude
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases owns : upperSiteLabel s=i
  · simp only [if_pos owns]
    by_cases live : d s x=0
    · rw [live,mul_zero]
    · have «on» := interior_subset (marked s (subset_tsupport _ live))
      change σ s x = 1 at «on»
      have off : donorFraction σ upperSiteLabel i x=0 :=
        Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ s,owns⟩) (by rw [«on»,sub_self])
      simp [physicalLeftMultiplier,off]
  · simp [owns]

/-- Rescale the physical weighted rows by the actual early diagonal.
The pulse has identity multiplier. The result is the original full
coupled row family, including the entire primary Hessian sum. -/
theorem innerMultiplier_nativeGamma (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds σ : Site → M → ℝ)
    (rangeσ : ∀ s, range (σ s) ⊆ Icc 0 1) (marked : ∀ s, tsupport (d s) ⊆ interior {x | σ s x=1})
    (strength : ℝ) (hs : 0<strength) (ε δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    {lo hi : ℝ} (mark : PaidMark n M lo hi) (i : Ax) :
    let x := mark.1
    let row (x : M) (i : Ax) := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
    let solved (i : Ax) (x : M) := solvedScalarFamily (nativeMeasuring «D») ds row ε x i
    let amplitude (j : Ax) := siteAmplitude upperSiteLabel d j x
    let recv := fundedReceiver «D».name
    let angle (j a : Fin 2) (g : Fin (count n)) := (publicAngle (fundedTorusAxis n) z.elementary a g j mark.2.1).toReal
    let W : Ax → ℝ := Fin.lastCases mark.2.2.val (fun j : Fin «D».beforePulse => physicalDonorWeight σ upperSiteLabel strength j.castSucc x)
    let A : Ax → ℝ := Fin.lastCases (1:ℝ) (fun j : Fin «D».beforePulse => physicalLeftMultiplier σ upperSiteLabel strength j.castSucc x)
    A i • intrinsicMasterRows (I:=IM n) solved (publicScalar (fundedTorusAxis n) z raw) recv W amplitude δ C
      (restoredMasterCode z «D».name recv (rowCode code)) (angle 0) (angle 1) x i =
      nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark i := by
  intro x row solved amplitude recv angle W A
  have diag : A i*W i=pulseDiagonal (Fin.last «D».beforePulse) mark.2.2.val i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [A,W,pulseDiagonal]
    · simpa [A,W,pulseDiagonal,Fin.castSucc_ne_last] using
        multiplier_times_weight σ rangeσ upperSiteLabel hs j.castSucc x
  have amp : A i*amplitude i=amplitude i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [A]
    · simpa only [A,amplitude,Fin.lastCases_castSucc] using
        innerMultiplier_siteAmplitude «D» d σ marked strength j.castSucc x
  change A i • (W i • _ + (δ*amplitude i) • _) = (pulseDiagonal (Fin.last «D».beforePulse) mark.2.2.val i) • _ + (δ*amplitude i) • _
  rw [smul_add,smul_smul,smul_smul,diag,mul_left_comm (A i) δ,amp]
  rfl

/-- The recursive TB07 recipe reads every ordinary amplitude from the
same inner selector, while the pulse is read in the true final ordinary
state at its own radius. The same state also gives the independent
period mean in the metric debit. -/
theorem innerPulse_realized_readings {d₀ k : ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (ds σ : Site → M → ℝ)
    (ε strength : ℝ) (weight : Fin k → M → ℝ) (F : M → Eu (d₀+(«D».beforePulse+1)))
    (cols : InitialColumns M (d₀+(«D».beforePulse+1)) «D».beforePulse k)
    (r : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (μ : Fin «D».beforePulse → ℝ)
    (rp : Installation.FiniteInstallationFamily.Scale) (up : ℝ) :
    let data := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
    let st := realize (n:=n) data cols F r μ rp up
    ∀ (valid : cols.Valid (n:=n) data F)
      (doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n:=n) (st j).F (st (j+1)).F),
      let prior := st «D».beforePulse
      let carry := realize_carries data cols F r μ rp up valid doors «D».beforePulse
      let p := incomingPulseMark data cols F prior valid carry rp
      (∀ inv : Eu n → M, ∀ i : Ax, terminalHistoryStrength data cols prior rp inv i =
        paidHistoryStrength «D» σ strength (fun x => (p x).val) i ∘ inv) ∧
      ∀ x, (p x).val ∈ Ioo (materialPulseLower k) (materialPulseUpper k) ∧
        ∀ period, PulseCompanion.energy period (fun t => pulseK data cols prior (x,t)) =
          PulseCompanion.energy period (fun t => pulseK data cols (start F) (x,t)) := by
  intro data st valid doors prior carry p
  constructor
  · intro inv i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · funext x
      simp only [terminalHistoryStrength,paidHistoryStrength,Fin.lastCases_last,Function.comp_apply]
      exact one_mul _
    · simp only [terminalHistoryStrength,paidHistoryStrength,Fin.lastCases_castSucc,
        innerPulseRecipe,strengthRecipe,physicalDonorWeight,physicalLeftMultiplier,data]
      rfl
  · exact realizedPulse_measurements data cols F r μ rp up valid doors

open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped TensorProduct Bundle
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance innerRelationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _
private local instance innerSquareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)
private local instance innerOldNorm (x : M) : NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore (IM n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (Eu n)))
private local instance innerOldSpace (x : M) : NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore (IM n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (Eu n)))

/-- Restore the original coupled tensors at the genuine radial mark
of the repaired installation. The Fourier primitive and four-part
debit are the two physical objects used by the paid window. -/
theorem innerPulse_installedAcceleration_gamma {N k : ℕ} {f : M → ReferenceAmbient n}
    (raw : «D».Inputs → M → ℝ) (hf : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (seed : UnitReferenceSeed (E:=Eu n) f)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds σ : Site → M → ℝ)
    (ε δ strength : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) (weight : Fin k → M → ℝ)
    (F : M → Eu N) (cols : InitialColumns M N «D».beforePulse k)
    (radii : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (μ : Fin «D».beforePulse → ℝ)
    (rp : Installation.FiniteInstallationFamily.Scale) (up : ℝ) (ord : Fin «D».beforePulse → ℝ)
    (pulseRatio terminalRatio : ℝ) (a : NormalCoefficientParameters n) (c : M) (center : Eu n)
    (s : Installation.TerminalMetricBudget.Scale) (y v w : Eu n)
    (hy : center+(s:ℝ) • y∈(extChartAt (IM n) c).target)
    (place : (r : Eu n) → normalSpace (I:=IM n) f ((extChartAt (IM n) c).symm r) →ₗᵢ[ℝ] Eu N)
    (axis : Ax → Eu n → Eu N) :
    let data := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
    let st := realize (n:=n) data cols F radii μ rp up
    ∀ (valid : cols.Valid (n:=n) data F)
      (doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n:=n) (st j).F (st (j+1)).F),
      let prior := st «D».beforePulse
      let carry := realize_carries data cols F radii μ rp up valid doors «D».beforePulse
      let pulse := incomingPulseMark data cols F prior valid carry rp
      let debit := nativeSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ord pulseRatio terminalRatio
        data.amplitude data.pulseAmplitude (fun x =>
          PulseCompanion.energy (2*Real.pi) (fun t => pulseK data cols (start F) (x,t)))
      let inv := (extChartAt (IM n) c).symm
      let r := center+(s:ℝ) • y
      let x := inv r
      let hx : x∈(extChartAt (IM n) c).source := (extChartAt (IM n) c).map_target hy
      let tangent := (chart_tangent_equiv hx).choose.symm
      let Q := stressProductProbe x (tangent v) (tangent w)
      let mark : PaidMark n M (materialPulseLower k) (materialPulseUpper k) :=
        (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x,pulse x)
      let Γ := nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark
      let B := fun l => (terminalSpray seed inv (pulse ∘ inv) a l r).toLinearMap
      let R := originalFourierResidual «D» raw z sf ds x B mark.2.1
      let phases (u : M) (i : Ax) := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i u
      let solved (i : Ax) (u : M) := solvedScalarFamily (nativeMeasuring «D») ds phases ε u i
      let p := data.pulseAmplitude x*‖pulseK data cols prior (x,(rp:ℝ)⁻¹*data.pulsePhase x)‖
      let diag (i : Ax) := pulseDiagonal (Fin.last «D».beforePulse) p i *
        originalSquare (I:=IM n) x (mvfderiv (IM n) (solved i) x) Q
      installedAcceleration (paidNativeFourier «D» raw z seed inv (pulse ∘ inv) a) (chartTerminalDebit debit inv)
        place axis center s y v w + (∑ i, diag i • axis i r) =
        place r (R Q) + ∑ i, Γ i (tangent v) (tangent w) • axis i r := by
  intro data st valid doors prior carry pulse debit inv r x hx tangent Q mark Γ B R phases solved p diag
  have h := installedAcceleration_gamma «D» raw z seed sf ds pulse a m ρ θ d δ C code ε
    ord pulseRatio terminalRatio data.amplitude data.pulseAmplitude
    (fun x => PulseCompanion.energy (2*Real.pi) (fun t => pulseK data cols (start F) (x,t)))
    hf c center s y v w hy (pulse x) place axis
  have hp : p=(pulse x).val := one_mul _
  simp only [diag,hp]
  exact h

end Installation

end CriticalEmbedding.Endpoint
