import CriticalEmbedding.Endpoint.InstalledQuarticEndpoint

/-!
# The fixed-installation successor-cap ledger

The eight late reads are the actual, already selected W7 cap families. They
can restrict every successor, but may not change the purchased initial
amplitude. The endpoint reads here use the real `finiteExitCap`, not an
independent surrogate cap or a new hypothesis on a reached state.
-/

noncomputable section

set_option autoImplicit false

open Manifold
open scoped ContDiff

namespace CriticalEmbedding.Feedback.Neon2PostInstallCapLedger

open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing

inductive LateCapKey
  | pde | angle | row | charge | wide | perturb | frame | extra

structure LateCaps where
  pde : ℕ → ℝ
  angle : ℕ → ℝ
  row : ℕ → ℝ
  charge : ℕ → ℝ
  wide : ℕ → ℝ
  perturb : ℕ → ℝ
  frame : ℕ → ℝ
  extra : ℕ → ℝ

namespace LateCaps

def read (L : LateCaps) : LateCapKey → ℕ → ℝ
  | .pde => L.pde
  | .angle => L.angle
  | .row => L.row
  | .charge => L.charge
  | .wide => L.wide
  | .perturb => L.perturb
  | .frame => L.frame
  | .extra => L.extra

/-- The order and association are literally those of the W7 root proof. -/
def meet (L : LateCaps) (r : ℕ) : ℝ :=
  min (L.pde r) (min (L.angle r) (min (L.row r) (min (L.charge r)
    (min (L.wide r) (min (L.perturb r) (min (L.frame r) (L.extra r)))))))

theorem le_meet_iff (L : LateCaps) (r : ℕ) (x : ℝ) :
    x ≤ L.meet r ↔ ∀ key : LateCapKey, x ≤ L.read key r := by
  simp only [meet, le_min_iff]
  constructor
  · intro h key
    cases key
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2
  · intro h
    exact ⟨h .pde, h .angle, h .row, h .charge, h .wide, h .perturb, h .frame, h .extra⟩

theorem meet_pos (L : LateCaps) (r : ℕ) (h : ∀ key : LateCapKey, 0 < L.read key r) :
    0 < L.meet r := by
  exact lt_min (h .pde) (lt_min (h .angle) (lt_min (h .row) (lt_min (h .charge)
    (lt_min (h .wide) (lt_min (h .perturb) (lt_min (h .frame) (h .extra)))))))

/-- Retain the analytically purchased entry at zero; only successors pay
the eight additionally realized prices. -/
def fold (L : LateCaps) (old : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r = 0 then old 0 else min (old r) (L.meet r)

theorem fold_zero (L : LateCaps) (old : ℕ → ℝ) : L.fold old 0 = old 0 := by
  simp only [fold, if_pos rfl]

theorem fold_le_old (L : LateCaps) (old : ℕ → ℝ) (r : ℕ) : L.fold old r ≤ old r := by
  by_cases hr : r = 0
  · subst r
    exact (L.fold_zero old).le
  · rw [fold, if_neg hr]
    exact min_le_left _ _

theorem fold_pos (L : LateCaps) (old : ℕ → ℝ) (hold : ∀ r, 0 < old r)
    (hLate : ∀ r, r ≠ 0 → ∀ key : LateCapKey, 0 < L.read key r) :
    ∀ r, 0 < L.fold old r := by
  intro r
  by_cases hr : r = 0
  · subst r
    rw [L.fold_zero]
    exact hold 0
  · rw [fold, if_neg hr]
    exact lt_min (hold r) (L.meet_pos r (hLate r hr))

theorem fold_read (L : LateCaps) (old : ℕ → ℝ) {r : ℕ} {x : ℝ}
    (hx : x ≤ L.fold old r) (hr : r ≠ 0) (key : LateCapKey) :
    x ≤ L.read key r := by
  rw [fold, if_neg hr] at hx
  exact (L.le_meet_iff r x).mp (hx.trans (min_le_right _ _)) key

universe u v

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  {ι : Type v} [Fintype ι]

/-- The old true uniform exit budget remains paid at every stage. -/
theorem old_exit_cap_le (L : LateCaps) (A : BufferedScalarAtlas ι n M)
    (B : PhysicalTransferBlocks A) (old : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (r : ℕ) :
    finiteExitCap A B (L.fold old) ρ hρ r ≤ finiteExitCap A B old ρ hρ r := by
  simp only [finiteExitCap, localConstructionCap, PhysicalTransferBlocks.analyticCap,
    physicalUniformThreshold]
  exact min_le_min (min_le_min (min_le_min (L.fold_le_old old r) le_rfl) le_rfl) le_rfl

/-- Agreement of the input at zero preserves the already-purchased
installed amplitude exactly, not just up to a new upper bound. -/
theorem preserves_installed_amplitude (L : LateCaps) (A : BufferedScalarAtlas ι n M)
    (B : PhysicalTransferBlocks A) (old initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (h₀ : old 0 = initial 0) :
    installedQuarticAmplitude A B (L.fold old) ρ hρ =
      installedQuarticAmplitude A B initial ρ hρ := by
  have h : L.fold old 0 = initial 0 := (L.fold_zero old).trans h₀
  unfold installedQuarticAmplitude
  refine physicalInitialAmplitude_initial_congr A B.block B.block _ _ ρ hρ rfl ?_
  simp only [finiteExitCap, localConstructionCap, PhysicalTransferBlocks.analyticCap,
    physicalUniformThreshold, h]

theorem installed_entry_paid (L : LateCaps) (A : BufferedScalarAtlas ι n M)
    (B : PhysicalTransferBlocks A) (old initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (h₀ : old 0 = initial 0) (hold : ∀ r, 0 < old r)
    (hLate : ∀ r, r ≠ 0 → ∀ key : LateCapKey, 0 < L.read key r) :
    installedQuarticAmplitude A B initial ρ hρ ≤ finiteExitCap A B (L.fold old) ρ hρ 0 := by
  rw [← L.preserves_installed_amplitude A B old initial ρ hρ h₀]
  exact (installedQuarticAmplitude_spec A B (L.fold old) (L.fold_pos old hold hLate) ρ hρ).2.2

/-- Use the actual endpoint allowance of the reached state once, and read
any (hence all) of the selected successor caps with no second search. -/
theorem read_reached (L : LateCaps) (A : BufferedScalarAtlas ι n M)
    (B : PhysicalTransferBlocks A) (old : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    {r : ℕ} {x : ℝ} (hx : x ≤ finiteExitCap A B (L.fold old) ρ hρ r)
    (hr : r ≠ 0) (key : LateCapKey) :
    x ≤ L.read key r := by
  have hfold : finiteExitCap A B (L.fold old) ρ hρ r ≤ L.fold old r := by
    unfold finiteExitCap localConstructionCap PhysicalTransferBlocks.analyticCap physicalUniformThreshold
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  exact L.fold_read old (hx.trans hfold) hr key

end LateCaps
end CriticalEmbedding.Feedback.Neon2PostInstallCapLedger
