import CriticalEmbedding.Reference.CriticalSeed
import CriticalEmbedding.Coefficients.OriginalPulseMarkedPacket

/-! Identify the entire graph-coordinate recursion with the literal
critical-dimensional recursion. The coordinate isometry is a finite
index cast, so the ordinary steps, the polar operators, the pulse
waveform and the debit all transport along the same dimension equality. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Function Set Manifold Bundle GlobalEmbedding.Paper CriticalEmbedding.Reference
  Installation Installation.FiniteInstallationFamily NativeStress
open scoped ContDiff Classical InnerProductSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

/- The transport below only needs the finite coordinate change. Keep these
definitions independent of the horizontal payment and election theorems.
The graph-facing names can use the same terms by definitional equality. -/
namespace HistoryCoordinates
variable {pos : 0<n}
local notation "Amb" => ReferenceAmbient n
local notation "Q" => ((n-2)*(n-1)/2)

theorem inventory_height_count («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) : «D».beforePulse+1=Q := by
  rw [«D».heldCount,Nat.choose_two_right,show n-1-1=n-2 by omega,Nat.mul_comm]

/-- Reindexing by equality makes both block embeddings commute with
the stored finite name, including the last pulse. -/
def blockIndexIsometry {a b : ℕ} (h : a=b) : CriticalEmbedding.E a ≃ₗᵢ[ℝ] CriticalEmbedding.E b := by
  subst b
  exact LinearIsometryEquiv.refl ℝ _

private theorem cast_graph {a b m : ℕ} (eq : a=b) (f : M → CriticalEmbedding.E m)
    (height : M → CriticalEmbedding.E a) (s : ℝ) (x : M) :
    blockIndexIsometry (congrArg (fun j => m+j) eq.symm)
      (referenceGraph f (blockIndexIsometry eq ∘ height) s x)=referenceGraph f height s x := by
  subst b
  rfl

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
local notation "Paid" => CriticalEmbedding.E («D».beforePulse+1)
local notation "Graph" => CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))

def inventoryHeight («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) : M → CriticalEmbedding.E («D».beforePulse+1) :=
  blockIndexIsometry (inventory_height_count (M := M) (n := n) (pos := pos) «D»).symm ∘ height

def inventoryGraphCoordinates («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) (h₇ : 7≤n) :
    CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1)) ≃ₗᵢ[ℝ] CriticalEmbedding.E (criticalDim n) :=
  (blockIndexIsometry (congrArg (fun j => (2*n-1)+j) (inventory_height_count (M := M) (n := n) (pos := pos) «D»))).trans
    (criticalGraphCoordinates n h₇)

theorem inventoryGraphCoordinates_graph (h₇ : 7≤n) (f : M → Amb) (height : M → CriticalEmbedding.E Q)
    (s : ℝ) (x : M) : inventoryGraphCoordinates «D» h₇ (referenceGraph f (inventoryHeight «D» height) s x)=
      criticalGraphCoordinates n h₇ (referenceGraph f height s x) := by
  apply congrArg (criticalGraphCoordinates n h₇)
  exact cast_graph (inventory_height_count (M := M) (n := n) (pos := pos) «D»).symm f height s x

end HistoryCoordinates

open HistoryCoordinates

private theorem finiteIndexIsometry {a b : ℕ} (h : a=b) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)=blockIndexIsometry h := by
  subst b
  ext v i
  rfl

private theorem finiteIndexIsometry_trans {a b c : ℕ} (first : a=b) (next : b=c) :
    (blockIndexIsometry first).trans (blockIndexIsometry next)=blockIndexIsometry (first.trans next) := by
  subst b
  subst c
  ext v
  rfl

section Cast
variable {a b m k : ℕ} (h : a=b) (data : Recipe M m k) (cols : InitialColumns M a m k)
  (F : M → CriticalEmbedding.E a) (width : Fin m → Installation.FiniteInstallationFamily.Scale) (slope : Fin m → ℝ) (r : Installation.FiniteInstallationFamily.Scale) (p : ℝ)

def reindexInitialColumns {M : Type*} {a b m k : ℕ} (h : a=b) (cols : InitialColumns M a m k) :
    InitialColumns M b m k := h ▸ cols

def reindexPhysicalState {M : Type*} {a b : ℕ} (h : a=b) (state : State M a) : State M b :=
  h ▸ state

local notation "J" => blockIndexIsometry h
local notation "cols'" => reindexInitialColumns h cols
local notation "run" => realize (n := n) data cols F width slope r p
local notation "run'" => realize (n := n) data cols' (J ∘ F) width slope r p

theorem reindexInitialColumns_read (x : M) :
    (∀ i,(cols').measured i x=J (cols.measured i x)) ∧ (cols').spare x=J (cols.spare x) ∧
    ∀ i,(cols').weak i x=J (cols.weak i x) := by
  subst b
  exact ⟨fun _ => rfl,rfl,fun _ => rfl⟩

theorem reindexPhysicalState_map (state : State M a) :
    (reindexPhysicalState h state).F=J ∘ state.F := by
  subst b
  rfl

theorem reindexPhysicalState_operator (state : State M a) (x : M) (v : CriticalEmbedding.E a) :
    (reindexPhysicalState h state).G x (J v)=J (state.G x v) := by
  subst b
  rfl

theorem reindex_history_state (j : ℕ) : run' j=reindexPhysicalState h (run j) := by
  subst b
  rfl

theorem reindex_history_map (j : ℕ) :
    historyMap (n := n) data cols' (J ∘ F) width slope r p j=J ∘ historyMap (n := n) data cols F width slope r p j := by
  subst b
  rfl

theorem reindex_history_debit (j : ℕ) :
    historyDebit (n := n) data cols' (J ∘ F) width slope r p j=historyDebit (n := n) data cols F width slope r p j := by
  subst b
  rfl

theorem reindex_history_pulse (j : ℕ) (x : M) (t : ℝ) :
    pulseK data cols' (run' j) (x,t)=J (pulseK data cols (run j) (x,t)) := by
  subst b
  rfl

theorem reindex_initial_valid : (cols').Valid (n := n) data (J ∘ F) ↔ cols.Valid (n := n) data F := by
  subst b
  rfl

theorem reindex_history_doors :
    (∀ j≤m,ProjectionDoor (n := n) (run' j).F (run' (j+1)).F) ↔
      ∀ j≤m,ProjectionDoor (n := n) (run j).F (run (j+1)).F := by
  subst b
  rfl

theorem reindex_history_carries (j : ℕ) :
    Carries (n := n) (J ∘ F) (run' j) ↔ Carries (n := n) F (run j) := by
  subst b
  rfl

theorem reindex_incoming_pulse (valid : cols.Valid (n := n) data F)
    (carry : Carries (n := n) F (run m))
    (valid' : (cols').Valid (n := n) data (J ∘ F)) (carry' : Carries (n := n) (J ∘ F) (run' m)) :
    incomingPulseMark data cols' (J ∘ F) (run' m) valid' carry' r=
      incomingPulseMark data cols F (run m) valid carry r := by
  subst b
  rfl

end Cast

section Material
variable {pos : 0<n} («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) (h₇ : 7≤n)
local notation "OldN" => ((2*n-1)+(«D».beforePulse+1))
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Gr" => CriticalEmbedding.E OldN
local notation "Amb" => ReferenceAmbient n
local notation "N" => criticalDim n

theorem inventory_target_size («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) :
    (2*n-1)+(«D».beforePulse+1)=criticalDim n := by
  refine (congrArg (fun j : ℕ => (2*n-1)+j) (inventory_height_count (M := M) (n := n) (pos := pos) «D»)).trans ?_
  have dims (d : ℕ) : (2*d-1)+(d-2)*(d-1)/2 = criticalDim d := by
    by_cases hd : 7 ≤ d
    · exact (Phase1Check.reference_inventory d hd).1
    · have small : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
      rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact dims n

theorem inventoryGraphCoordinates_index :
    inventoryGraphCoordinates «D» h₇=blockIndexIsometry (inventory_target_size «D») := by
  let eqHeight : ((2*n-1)+(«D».beforePulse+1)) = (2*n-1)+(n-2)*(n-1)/2 :=
    congrArg (fun j : ℕ => (2*n-1)+j) (inventory_height_count (M := M) (n := n) (pos := pos) «D»)
  let eqTarget : (2*n-1)+(n-2)*(n-1)/2 = criticalDim n :=
    (Phase1Check.reference_inventory n h₇).1
  have seed : criticalGraphCoordinates n h₇=blockIndexIsometry eqTarget :=
    finiteIndexIsometry eqTarget
  exact (congrArg (fun A : CriticalEmbedding.E ((2*n-1)+(n-2)*(n-1)/2) ≃ₗᵢ[ℝ]
      CriticalEmbedding.E (criticalDim n) => (blockIndexIsometry eqHeight).trans A) seed).trans
    (finiteIndexIsometry_trans eqHeight eqTarget)

variable {k : ℕ} (data : Recipe M «D».beforePulse k) (cols : InitialColumns M ((2*n-1)+(«D».beforePulse+1)) «D».beforePulse k)
  (u : M → ReferenceAmbient n) (vertical : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
  (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (slope : Fin «D».beforePulse → ℝ) (r : Installation.FiniteInstallationFamily.Scale) (p : ℝ)
local notation "J" => inventoryGraphCoordinates «D» h₇
local notation "hsize" =>
  Eq.trans (congrArg (fun j : ℕ => (2*n-1)+j) (inventory_height_count (M := M) (n := n) (pos := pos) «D»))
    (And.left (Phase1Check.reference_inventory n h₇))
local notation "old" => referenceGraph u (inventoryHeight «D» vertical) s
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u vertical s)

def criticalHistoryColumns : InitialColumns M N «D».beforePulse k := reindexInitialColumns hsize cols

local notation "paid" => criticalHistoryColumns «D» h₇ cols
local notation "oldRun" => realize (n := n) data cols old width slope r p
local notation "actual" => realize (n := n) data paid physical width slope r p

private theorem index_graph_placement : blockIndexIsometry hsize ∘ old=physical := by
  exact (congrArg (fun A : Gr ≃ₗᵢ[ℝ] CriticalEmbedding.E (criticalDim n) => A ∘ old)
    (inventoryGraphCoordinates_index «D» h₇).symm).trans
      (funext (inventoryGraphCoordinates_graph «D» h₇ u vertical s))

theorem critical_history_valid : (paid).Valid (n := n) data physical ↔ cols.Valid (n := n) data old := by
  rw [←index_graph_placement «D» h₇ u vertical s]
  exact reindex_initial_valid hsize data cols old

theorem critical_history_realize (j : ℕ) : actual j=reindexPhysicalState hsize (oldRun j) := by
  rw [←index_graph_placement «D» h₇ u vertical s]
  exact reindex_history_state hsize data cols old width slope r p j

theorem critical_history_map (j : ℕ) : (actual j).F=J ∘ (oldRun j).F := by
  rw [critical_history_realize «D» h₇ data cols u vertical s width slope r p j,
    reindexPhysicalState_map hsize (oldRun j),inventoryGraphCoordinates_index «D» h₇] <;> rfl

theorem critical_history_operator (j : ℕ) (x : M) (v : Gr) :
    (actual j).G x (J v)=J ((oldRun j).G x v) := by
  rw [critical_history_realize «D» h₇ data cols u vertical s width slope r p j,inventoryGraphCoordinates_index «D» h₇]
  exact reindexPhysicalState_operator hsize (oldRun j) x v

theorem critical_history_debit (j : ℕ) :
    historyDebit (n := n) data paid physical width slope r p j=historyDebit (n := n) data cols old width slope r p j := by
  rw [←index_graph_placement «D» h₇ u vertical s]
  exact reindex_history_debit hsize data cols old width slope r p j

theorem critical_history_doors :
    (∀ j≤«D».beforePulse,ProjectionDoor (n := n) (actual j).F (actual (j+1)).F) ↔
      ∀ j≤«D».beforePulse,ProjectionDoor (n := n) (oldRun j).F (oldRun (j+1)).F := by
  rw [←index_graph_placement «D» h₇ u vertical s]
  exact reindex_history_doors hsize data cols old width slope r p

theorem critical_history_carries (j : ℕ) :
    Carries (n := n) physical (actual j) ↔ Carries (n := n) old (oldRun j) := by
  rw [←index_graph_placement «D» h₇ u vertical s]
  exact reindex_history_carries hsize data cols old width slope r p j

theorem critical_history_waveform (j : ℕ) (x : M) (t : ℝ) :
    pulseK data paid (actual j) (x,t)=J (pulseK data cols (oldRun j) (x,t)) := by
  rw [←index_graph_placement «D» h₇ u vertical s,inventoryGraphCoordinates_index «D» h₇]
  exact reindex_history_pulse hsize data cols old width slope r p j x t

/-- No pulse coordinate or normal-gap evidence changes the reading when
the material coordinates are identified with the critical target. -/
theorem critical_history_incoming (valid : cols.Valid (n := n) data old)
    (carry : Carries (n := n) old (oldRun «D».beforePulse))
    (valid' : (paid).Valid (n := n) data physical)
    (carry' : Carries (n := n) physical (actual «D».beforePulse)) :
    incomingPulseMark (n := n) (M := M) (m := «D».beforePulse) (k := k) («N» := criticalDim n)
      data paid physical (actual «D».beforePulse) valid' carry' r=
      incomingPulseMark (n := n) (M := M) (m := «D».beforePulse) (k := k)
        («N» := (2*n-1)+(«D».beforePulse+1)) data cols old (oldRun «D».beforePulse) valid carry r := by
  revert valid' carry'
  rw [←index_graph_placement «D» h₇ u vertical s]
  intro vc cc
  exact reindex_incoming_pulse hsize data cols old width slope r p valid carry vc cc

end Material

#print axioms inventoryGraphCoordinates_index
#print axioms critical_history_realize
#print axioms critical_history_debit
#print axioms critical_history_incoming

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
