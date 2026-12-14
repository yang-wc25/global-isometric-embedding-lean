import CriticalEmbedding.Endpoint.ReferencePriceEndpoint

/-!
# Keeping the installed amplitude when a later purchase tightens the caps

The new zeroth allowance need only cover the actual amplitude. At later
indices the reference table reads the next cap, while the current density
estimate reads the present cap.
-/

noncomputable section

open Set Manifold GlobalEmbedding.Offline
open scoped ContDiff

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] {ι : Type*} [Fintype ι]

/-- Tightening one slot intersects the original endpoint cap with the
replacement for that slot. No other entry affects the intersection. -/
theorem finiteExitCap_tighter_at (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (tail initial : ℕ → ℝ) (guard : ℝ) (hg : 0 < guard) (r : ℕ)
    (under : tail r ≤ initial r) :
    finiteExitCap A B tail guard hg r = min (finiteExitCap A B initial guard hg r) (tail r) := by
  have meet {a t : ℝ} (b c d : ℝ) (le : t ≤ a) :
      min (min (min t b) c) d = min (min (min (min a b) c) d) t := by
    calc
      _ = min (min (min (min a t) b) c) d := by rw [min_eq_right le]
      _ = _ := by simp only [min_assoc, min_left_comm, min_comm]
  dsimp only [finiteExitCap, localConstructionCap, PhysicalTransferBlocks.analyticCap,
    physicalUniformThreshold]
  exact meet _ _ _ under

/-- A necessary and sufficient condition at the first slot. In particular,
replacing a larger original request by the installed amplitude is allowed. -/
theorem installedQuarticAmplitude_tighter_iff (A : BufferedScalarAtlas ι n M)
    (B : PhysicalTransferBlocks A) (tail initial : ℕ → ℝ) (guard : ℝ) (hg : 0 < guard)
    (under : tail 0 ≤ initial 0) :
    installedQuarticAmplitude A B tail guard hg = installedQuarticAmplitude A B initial guard hg ↔
    installedQuarticAmplitude A B initial guard hg ≤ tail 0 := by
  have meet (a t b : ℝ) :
      min (1/2) (min (min a t) b) = min (min (1/2) (min a b)) t := by
    simp only [min_assoc, min_left_comm, min_comm]
  have eq : installedQuarticAmplitude A B tail guard hg =
      min (installedQuarticAmplitude A B initial guard hg) (tail 0) := by
    dsimp only [installedQuarticAmplitude, physicalInitialAmplitude, physicalUniformThreshold]
    rw [finiteExitCap_tighter_at A B tail initial guard hg 0 under]
    exact meet _ _ _
  rw [eq]
  exact ⟨fun same ↦ same.symm.le.trans (min_le_right _ _), fun fits ↦ min_eq_left fits⟩

/-- The common grid must cover the installed amplitude at its first
slot. Its positivity alone is insufficient. All later slots may be
intersected with the grid and the actual amplitude simultaneously. -/
theorem installedQuarticAmplitude_common_grid_iff
    (A : BufferedScalarAtlas ι n M) (B : PhysicalTransferBlocks A)
    (budget common : ℕ → ℝ) (guard : ℝ) (hg : 0 < guard) :
    let h := installedQuarticAmplitude A B budget guard hg
    let tail := fun r ↦ min (min (budget r) (common r)) h
    installedQuarticAmplitude A B tail guard hg = h ↔ h ≤ common 0 := by
  intro h tail
  have first : h ≤ budget 0 :=
    (installedQuarticAmplitude_tighter_iff A B budget budget guard hg le_rfl).mp rfl
  have under : tail 0 ≤ budget 0 := (min_le_left _ _).trans (min_le_left _ _)
  exact (installedQuarticAmplitude_tighter_iff A B tail budget guard hg under).trans
    ⟨fun le ↦ le.trans ((min_le_left _ _).trans (min_le_right _ _)),
     fun le ↦ le_min (le_min first le) le_rfl⟩

/-- Intersect every slot with the physical grid and the actual initial
amplitude. At every block this has exactly the effect of requiring all
three original inequalities, with the same metric and blocks. -/
theorem EndpointReferenceTable.restrict_common_grid
    {A : BufferedScalarAtlas ι n M} {B : PhysicalTransferBlocks A}
    {c : ι → E n} {s : {r : ℝ // 0 < r}} {F : M → E (criticalDim n)}
    {budget : ℕ → ℝ} {guard : ℝ} {hg : 0 < guard}
    (table : EndpointReferenceTable A B c s F budget guard hg)
    (common : ℕ → ℝ) (paid : ∀ r, 0 < budget r) (pos : ∀ r, 0 < common r)
    (first : installedQuarticAmplitude A B budget guard hg ≤ common 0) :
    let h := installedQuarticAmplitude A B budget guard hg
    let tail := fun r ↦ min (min (budget r) (common r)) h
    (∀ r, 0 < tail r ∧ tail r ≤ budget r) ∧ tail 0 = h ∧
    installedQuarticAmplitude A B tail guard hg = h ∧ h ≤ finiteExitCap A B tail guard hg 0 ∧
    EndpointReferenceTable A B c s F tail guard hg ∧
    ∀ r t, t ≤ finiteExitCap A B tail guard hg r ↔
      t ≤ finiteExitCap A B budget guard hg r ∧ t ≤ common r ∧ t ≤ h := by
  intro h tail
  have capPos (r : ℕ) : 0 < finiteExitCap A B budget guard hg r :=
    (finiteExitCap_spec A B (fun _ ↦ 0) ⟨1,zero_lt_one⟩ le_rfl budget paid guard hg r).1
  have spec := physicalInitialAmplitude_spec A B.block (finiteExitCap A B budget guard hg) guard hg capPos
  have entered : h ≤ finiteExitCap A B budget guard hg 0 := spec.2.2.trans (min_le_left _ _)
  have under (r : ℕ) : tail r ≤ budget r := (min_le_left _ _).trans (min_le_left _ _)
  have paidHead : h ≤ budget 0 :=
    (installedQuarticAmplitude_tighter_iff A B budget budget guard hg le_rfl).mp rfl
  have split (r : ℕ) (t : ℝ) : t ≤ finiteExitCap A B tail guard hg r ↔
      t ≤ finiteExitCap A B budget guard hg r ∧ t ≤ common r ∧ t ≤ h := by
    rw [finiteExitCap_tighter_at A B tail budget guard hg r (under r)]
    have old : finiteExitCap A B budget guard hg r ≤ budget r :=
      (finiteExitCap_le_uniform A B budget guard hg r).trans (min_le_left _ _)
    simp only [tail, le_min_iff]
    exact ⟨fun ht ↦ ⟨ht.1,ht.2.1.2,ht.2.2⟩,
      fun ht ↦ ⟨ht.1,⟨ht.1.trans old,ht.2.1⟩,ht.2.2⟩⟩
  refine ⟨fun r ↦ ⟨lt_min (lt_min (paid r) (pos r)) spec.1,under r⟩,
    min_eq_right (le_min paidHead first),
    (installedQuarticAmplitude_common_grid_iff A B budget common guard hg).mpr first,
    (split 0 h).mpr ⟨entered,first,le_rfl⟩,?_,split⟩
  intro r t u hp limit
  exact table r t u hp ((split (r+1) t).mp limit).1

/-- The reference estimate only reads slots strictly after zero.
An enlarged zeroth slot also preserves the old cap on every state
whose amplitude was already below the former zeroth allowance. -/
private theorem EndpointReferenceTable.replace_first
    {A : BufferedScalarAtlas ι n M} {B : PhysicalTransferBlocks A}
    {c : ι → E n} {s : {r : ℝ // 0 < r}} {F : M → E (criticalDim n)}
    {old : ℕ → ℝ} {guard : ℝ} {hg : 0 < guard}
    (table : EndpointReferenceTable A B c s F old guard hg)
    (head : ℝ) (covers : old 0 ≤ head) :
    let exposed := fun r : ℕ ↦ if r = 0 then head else old r
    EndpointReferenceTable A B c s F exposed guard hg ∧
      ∀ r t, t ≤ old 0 → t ≤ finiteExitCap A B exposed guard hg r →
        t ≤ finiteExitCap A B old guard hg r := by
  intro exposed
  have after (r : ℕ) (pos : r ≠ 0) :
      finiteExitCap A B exposed guard hg r = finiteExitCap A B old guard hg r :=
    finiteExitCap_congr_at A B exposed old guard hg r (if_neg pos)
  constructor
  · intro r t u hp limit
    exact table r t u hp (limit.trans_eq (after (r+1) (Nat.succ_ne_zero r)))
  intro r t initial limit
  by_cases zero : r = 0
  · subst r
    have first : old 0 ≤ exposed 0 := by
      dsimp only [exposed]
      rw [if_pos rfl]
      exact covers
    rw [finiteExitCap_tighter_at A B old exposed guard hg 0 first]
    exact le_min limit initial
  exact limit.trans_eq (after r zero)

/-- Choose all the positive future density allowances together, keeping
the original zeroth slot of the already refined book. That slot may be
strictly below the initial request, provided the measured amplitude fits. -/
theorem EndpointReferenceTable.buy_density_tail
    {A : BufferedScalarAtlas ι n M} {B : PhysicalTransferBlocks A}
    {c : ι → E n} {s : {r : ℝ // 0 < r}} {F : M → E (criticalDim n)}
    {old : ℕ → ℝ} {guard : ℝ} {hg : 0 < guard}
    (table : EndpointReferenceTable A B c s F old guard hg)
    (request entry ceiling : ℕ → ℝ) (paid : ∀ k, 0 < old k ∧ old k ≤ request k)
    (first : installedQuarticAmplitude A B request guard hg ≤ old 0)
    (epos : ∀ k, 0 < entry k) (cpos : ∀ k, 0 < ceiling k)
    (prepaid : installedQuarticAmplitude A B request guard hg ≤ entry 0) :
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ request k) ∧ caps 0 = old 0 ∧
      installedQuarticAmplitude A B caps guard hg = installedQuarticAmplitude A B request guard hg ∧
      (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧ EndpointReferenceTable A B c s F caps guard hg ∧
      ∀ r h, h ≤ installedQuarticAmplitude A B request guard hg →
        h ≤ finiteExitCap A B caps guard hg r →
        h ≤ entry r ∧ h ≤ finiteExitCap A B old guard hg r := by
  let h := installedQuarticAmplitude A B request guard hg
  have amount : installedQuarticAmplitude A B old guard hg = h :=
    (installedQuarticAmplitude_tighter_iff A B old request guard hg (paid 0).2).mpr first
  let common := fun k : ℕ ↦ if k = 0 then entry k else min (entry k) (ceiling k)
  have pos (k : ℕ) : 0 < common k := by
    dsimp only [common]
    split
    · exact epos k
    · exact lt_min (epos k) (cpos k)
  have bought : installedQuarticAmplitude A B old guard hg ≤ common 0 := by
    dsimp only [common]
    rw [if_pos rfl,amount]
    exact prepaid
  let tail := fun k ↦ min (min (old k) (common k)) (installedQuarticAmplitude A B old guard hg)
  obtain ⟨small,zero,_,_,clipped,stage⟩ := table.restrict_common_grid common
    (fun k ↦ (paid k).1) pos bought
  have firstTail : tail 0 = h := zero.trans amount
  obtain ⟨restored,restrict⟩ := clipped.replace_first (old 0) (firstTail.le.trans first)
  let caps := fun k : ℕ ↦ if k = 0 then old 0 else tail k
  have same : caps 0 = old 0 := if_pos rfl
  refine ⟨caps,?_,same,(installedQuarticAmplitude_initial_congr A B caps old guard hg same).trans amount,
    ?_,restored,?_⟩
  · intro k
    by_cases z : k = 0
    · subst k
      rw [same]
      exact paid 0
    · dsimp only [caps]
      rw [if_neg z]
      exact ⟨(small k).1,(small k).2.trans (paid k).2⟩
  · intro k nonzero
    have under : tail k ≤ common k := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [caps]
    rw [if_neg nonzero]
    exact under.trans (by dsimp only [common]; rw [if_neg nonzero]; exact min_le_right _ _)
  intro r t start limit
  obtain ⟨previous,inGrid,_⟩ := (stage r t).mp (restrict r t (start.trans_eq firstTail.symm) limit)
  refine ⟨inGrid.trans ?_,previous⟩
  dsimp only [common]
  split
  · exact le_rfl
  · exact min_le_left _ _

/-- Restore the original zeroth request after a tighter preceding
purchase. Equality of the measured amplitudes suffices, even if that
purchase already clipped the zeroth request. -/
theorem EndpointReferenceTable.buy_density_at_installed_amplitude
    {A : BufferedScalarAtlas ι n M} {B : PhysicalTransferBlocks A}
    {c : ι → E n} {s : {r : ℝ // 0 < r}} {F : M → E (criticalDim n)}
    {old : ℕ → ℝ} {guard : ℝ} {hg : 0 < guard}
    (table : EndpointReferenceTable A B c s F old guard hg)
    (request entry ceiling : ℕ → ℝ) (paid : ∀ k, 0 < old k ∧ old k ≤ request k)
    (same : installedQuarticAmplitude A B old guard hg = installedQuarticAmplitude A B request guard hg)
    (epos : ∀ k, 0 < entry k) (cpos : ∀ k, 0 < ceiling k)
    (prepaid : installedQuarticAmplitude A B request guard hg ≤ entry 0) :
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ request k) ∧ caps 0 = request 0 ∧
      installedQuarticAmplitude A B caps guard hg = installedQuarticAmplitude A B request guard hg ∧
      (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧ EndpointReferenceTable A B c s F caps guard hg ∧
      ∀ r h, h ≤ installedQuarticAmplitude A B request guard hg →
        h ≤ finiteExitCap A B caps guard hg r →
        h ≤ entry r ∧ h ≤ finiteExitCap A B old guard hg r := by
  have first := (installedQuarticAmplitude_tighter_iff A B old request guard hg (paid 0).2).mp same
  let top := fun k : ℕ ↦ if k = 0 then request 0 else old k
  have zero : top 0 = request 0 := if_pos rfl
  have topPaid (k : ℕ) : 0 < top k ∧ top k ≤ request k := by
    by_cases z : k = 0
    · subst k
      rw [zero]
      exact ⟨(paid 0).1.trans_le (paid 0).2,le_rfl⟩
    · dsimp only [top]
      rw [if_neg z]
      exact paid k
  obtain ⟨restored,restrict⟩ := table.replace_first (request 0) (paid 0).2
  obtain ⟨caps,cost,head,amount,under,capped,stages⟩ :=
    restored.buy_density_tail request entry ceiling topPaid
      ((first.trans (paid 0).2).trans_eq zero.symm) epos cpos prepaid
  refine ⟨caps,cost,head.trans zero,amount,under,capped,?_⟩
  intro r t start limit
  obtain ⟨bound,original⟩ := stages r t start limit
  exact ⟨bound,restrict r t (start.trans first) original⟩

#print axioms EndpointReferenceTable.restrict_common_grid
#print axioms EndpointReferenceTable.buy_density_at_installed_amplitude
#print axioms finiteExitCap_tighter_at
#print axioms installedQuarticAmplitude_tighter_iff
#print axioms installedQuarticAmplitude_common_grid_iff
#print axioms EndpointReferenceTable.buy_density_tail

end CriticalEmbedding.Endpoint
