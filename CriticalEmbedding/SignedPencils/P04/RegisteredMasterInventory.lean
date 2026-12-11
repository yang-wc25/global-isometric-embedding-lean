import CriticalEmbedding.Endpoint.CarriedTerminalPacket
import CriticalEmbedding.SignedPencils.P04.RegisteredRecipePacketJet
import CriticalEmbedding.SignedPencils.P03.NativeMasterRowIdentification

/-! # The funded receiver, donor sites and master codes in the terminal packet

Each original receiver uses its supported donor sites and its elected
bank of modes. The terminal packet enumerates every site separately
for each of the three positions. Summing these original entries yields
the site amplitude times the same coded harmonic group.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Matrix Set Module GlobalEmbedding.Paper CriticalEmbedding.Endpoint CriticalEmbedding.Installation
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket
open CriticalEmbedding.Installation.SlowDebit CriticalEmbedding.Incidence
open scoped BigOperators Classical

variable {Ord Res Site X : Type*} {q k a : ℕ}
local notation "Modes" => Fin 2 × Fin k

/-- Preserve the original four-part data outside the master inventory.
The sites, the public bank and the coefficients used by the packet are
computed from the same maps as the funded held row. -/
def registeredFundedMasterData [Fintype Site] (base : FourPartData Ord Res (Fin q) Modes Site X)
    (target : Site → Fin q) (receiver : Fin q → Fin 2) (cut : Site → X → ℝ)
    (δ : ℝ) (C : Matrix (Fin k) (Fin a) ℝ) (code : Fin q → Fin a → ℝ) :
    FourPartData Ord Res (Fin q) Modes Site X :=
  { base with
    axes := Finset.univ
    modes := Finset.univ
    sites := fun i => Finset.univ.filter fun t => target t = i
    cutoff := cut
    masterAmplitude := δ
    code := fun i l => if l.1=receiver i then C.mulVec (code i) l.2 else 0 }

private theorem entry_sum_at_axis {Ax Mode : Type*} [DecidableEq Ax]
    (four : FourPartData Ord Res Ax Mode Site X) (x : X) (i : ↥four.axes)
    (val : Mode → Fin 3 → ℝ) :
    (∑ e : (Σ j : ↥four.axes, ↥(four.sites j.val) × ↥four.modes × Fin 3),
      if e.1.val=i.val then
      four.cutoff e.2.1.val x * (four.masterAmplitude * four.code e.1.val e.2.2.1.val) *
        val e.2.2.1.val e.2.2.2 else 0) =
    four.masterAmplitude * four.siteSum i.val x * ∑ l ∈ four.modes, four.code i.val l * ∑ h, val l h := by
  let idx := fun (j : ↥four.axes) => ↥(four.sites j.val) × ↥four.modes × Fin 3
  let term := fun (j : ↥four.axes) (e : idx j) => four.cutoff e.1.val x *
    (four.masterAmplitude * four.code j.val e.2.1.val) * val e.2.1.val e.2.2
  have one (j : ↥four.axes) :
      (∑ e : idx j, if j.val=i.val then term j e else 0) = if j=i then ∑ e : idx i, term i e else 0 := by
    by_cases h : j=i
    · subst j
      simp
    · have ne : j.val ≠ i.val := fun eq => h (Subtype.ext eq)
      simp [ne,h]
  change (∑ e : (Σ j : ↥four.axes, idx j), if e.1.val=i.val then term e.1 e.2 else 0) = _
  rw [Fintype.sum_sigma]
  change (∑ j : ↥four.axes, ∑ e : idx j, if j.val=i.val then term j e else 0) = _
  simp only [one]
  rw [Finset.sum_eq_single i (fun j _ h => if_neg h)
    (fun h => (h (Finset.mem_univ i)).elim), if_pos rfl]
  let G := ∑ l ∈ four.modes, four.code i.val l * ∑ h, val l h
  have hsite (s : ↥(four.sites i.val)) :
      (∑ e : ↥four.modes × Fin 3, term i (s,e)) = four.cutoff s.val x * (four.masterAmplitude * G) := by
    rw [Fintype.sum_prod_type]
    dsimp only [G]
    rw [← Finset.sum_coe_sort four.modes (fun l => four.code i.val l * ∑ h, val l h)]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro h _
    dsimp [term]
    ring
  rw [Fintype.sum_prod_type]
  change (∑ s : ↥(four.sites i.val), ∑ e : ↥four.modes × Fin 3, term i (s,e)) = _
  simp only [hsite,← Finset.sum_mul]
  rw [Finset.sum_coe_sort (four.sites i.val) (fun s => four.cutoff s x)]
  change four.siteSum i.val x * (four.masterAmplitude * G) = four.masterAmplitude * four.siteSum i.val x * G
  ring

/-- All primitive master entries on the given funded row. The input
`val` reads each actual bank/mode/position at its original phase. -/
theorem registered_funded_master_entry_sum [Fintype Site] (base : FourPartData Ord Res (Fin q) Modes Site X)
    (target : Site → Fin q) (receiver : Fin q → Fin 2) (cut : Site → X → ℝ)
    (δ : ℝ) (C : Matrix (Fin k) (Fin a) ℝ) (code : Fin q → Fin a → ℝ)
    (i : Fin q) (x : X) (val : Modes → Fin 3 → ℝ) :
    let four := registeredFundedMasterData base target receiver cut δ C code
    (∑ e : (Σ j : ↥four.axes, ↥(four.sites j.val) × ↥four.modes × Fin 3),
      if e.1.val=i then four.cutoff e.2.1.val x *
      (four.masterAmplitude * four.code e.1.val e.2.2.1.val) * val e.2.2.1.val e.2.2.2 else 0) =
      δ * siteAmplitude target cut i x *
        ∑ l : Fin k, C.mulVec (code i) l * ∑ h : Fin 3, val (receiver i,l) h := by
  intro four
  let ii : ↥four.axes := ⟨i,Finset.mem_univ i⟩
  refine (entry_sum_at_axis four x ii val).trans ?_
  have sites : four.siteSum ii.val x = siteAmplitude target cut i x := by
    change (∑ s ∈ Finset.univ.filter (fun s => target s=i), cut s x) = _
    simp only [Finset.sum_filter,siteAmplitude]
    refine Finset.sum_congr rfl ?_
    intro site _
    by_cases hits : target site = i <;> simp [hits]
  rw [sites]
  apply congrArg (fun g : ℝ => δ * siteAmplitude target cut i x * g)
  change (∑ t : Fin 2 × Fin k, (if t.1=receiver i then C.mulVec (code i) t.2 else 0) *
    ∑ h, val t h) = _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [ite_mul,zero_mul]
  simp

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_funded_master_entry_sum
