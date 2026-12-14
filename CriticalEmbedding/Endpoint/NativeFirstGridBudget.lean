import CriticalEmbedding.Feedback.FirstAdvanceBudget
import CriticalEmbedding.Endpoint.NativeTightenedEntrance

/-!
# Keep the paid first transition on the actual material grid

The common material entries are fixed before the installed map. Intersect
them with the requested allowances before buying the first transition.
Later reference refinements need only cover the already chosen amplitude
at slots zero and one. Clipping every slot at that amplitude preserves
the installation and makes both actual endpoint caps equal to it.
-/

noncomputable section

open Set Manifold Bundle
open scoped ContDiff

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation

universe u v
variable {n : ℕ} {M : Type u} {idx : Type v}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]

/-- Both material entries are bought before the first amplitude. -/
def nativeFirstGridBudget (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (request common : ℕ → ℝ) (guard : ℝ) (hg : 0 < guard) : ℕ → ℝ :=
  firstAdvanceBudget A B (fun r ↦ min (request r) (common r)) guard hg

theorem nativeFirstGridBudget_bounds
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (request common : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (guard : ℝ) (hg : 0 < guard) :
    ∀ r, 0 < nativeFirstGridBudget A B request common guard hg r ∧
      nativeFirstGridBudget A B request common guard hg r ≤ request r ∧
      nativeFirstGridBudget A B request common guard hg r ≤ common r := by
  let initial := fun r ↦ min (request r) (common r)
  have positive (r : ℕ) : 0 < initial r := lt_min (req r) (pos r)
  intro r
  have under := firstAdvanceBudget_le A B initial guard hg r
  exact ⟨firstAdvanceBudget_positive A B initial positive guard hg r,
    under.trans (min_le_left _ _),under.trans (min_le_right _ _)⟩

/-- The first cap and the next cap already cover the same amplitude,
before reference rows or a correction history have been selected. -/
theorem nativeFirstGridBudget_entrance
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (request common : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (guard : ℝ) (hg : 0 < guard) :
    let paid := nativeFirstGridBudget A B request common guard hg
    let h := installedQuarticAmplitude A B paid guard hg
    0 < h ∧ h < 1 ∧
      h ≤ finiteExitCap A B paid guard hg 0 ∧
      h ≤ finiteExitCap A B paid guard hg 1 ∧ h ≤ common 0 ∧ h ≤ common 1 := by
  intro paid h
  have positive (r : ℕ) : 0 < paid r :=
    (nativeFirstGridBudget_bounds A B request common req pos guard hg r).1
  have capPositive (r : ℕ) : 0 < finiteExitCap A B paid guard hg r :=
    (finiteExitCap_spec A B (fun _ ↦ 0) ⟨1,zero_lt_one⟩ le_rfl paid positive guard hg r).1
  have seed := physicalInitialAmplitude_spec A B.block (finiteExitCap A B paid guard hg)
    guard hg capPositive
  have first : h ≤ finiteExitCap A B paid guard hg 0 := seed.2.2.trans (min_le_left _ _)
  have next : h ≤ finiteExitCap A B paid guard hg 1 :=
    (firstAdvanceBudget_next A B (fun r ↦ min (request r) (common r))
      (fun r ↦ lt_min (req r) (pos r)) guard hg).1
  have commonAt (r : ℕ) : finiteExitCap A B paid guard hg r ≤ common r :=
    ((finiteExitCap_le_uniform A B paid guard hg r).trans (min_le_left _ _)).trans
      (nativeFirstGridBudget_bounds A B request common req pos guard hg r).2.2
  exact ⟨seed.1,seed.2.1.trans_lt (by norm_num),first,next,
    first.trans (commonAt 0),next.trans (commonAt 1)⟩

/-- A later refinement may lower the first two allowances as far as the
installed amplitude. On the final common grid both endpoint caps are
exactly that amplitude, so the actual first successor is still paid. -/
theorem nativeFirstGridBudget_clip
    (A : BufferedScalarAtlas idx n M) (B : PhysicalTransferBlocks A)
    (request common : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (guard : ℝ) (hg : 0 < guard) :
    let paid := nativeFirstGridBudget A B request common guard hg
    let h := installedQuarticAmplitude A B paid guard hg
    ∀ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ paid r) → h ≤ tail 0 → h ≤ tail 1 →
    let clipped := fun r ↦ min (min (tail r) (common r)) h
    (∀ r, 0 < clipped r ∧ clipped r ≤ request r ∧ clipped r ≤ common r ∧ clipped r ≤ h) ∧
      clipped 0 = h ∧ clipped 1 = h ∧
      installedQuarticAmplitude A B clipped guard hg = h ∧
      finiteExitCap A B clipped guard hg 0 = h ∧
      finiteExitCap A B clipped guard hg 1 = h ∧
      h^(65/32:ℝ) ≤ finiteExitCap A B clipped guard hg 1 := by
  intro paid h tail bounded first next clipped
  obtain ⟨hp,small,entered,advanced,commonZero,commonOne⟩ :=
    nativeFirstGridBudget_entrance A B request common req pos guard hg
  have under (r : ℕ) : clipped r ≤ paid r :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (bounded r).2
  have zero : clipped 0 = h := min_eq_right (le_min first commonZero)
  have one : clipped 1 = h := min_eq_right (le_min next commonOne)
  have same : installedQuarticAmplitude A B clipped guard hg = h :=
    (installedQuarticAmplitude_tighter_iff A B clipped paid guard hg (under 0)).mpr zero.ge
  have capZero : finiteExitCap A B clipped guard hg 0 = h := by
    rw [finiteExitCap_tighter_at A B clipped paid guard hg 0 (under 0),zero]
    exact min_eq_right entered
  have capOne : finiteExitCap A B clipped guard hg 1 = h := by
    rw [finiteExitCap_tighter_at A B clipped paid guard hg 1 (under 1),one]
    exact min_eq_right advanced
  refine ⟨?_,zero,one,same,capZero,capOne,?_⟩
  · intro r
    exact ⟨lt_min (lt_min (bounded r).1 (pos r)) hp,
      (under r).trans (nativeFirstGridBudget_bounds A B request common req pos guard hg r).2.1,
      (min_le_left _ _).trans (min_le_right _ _),min_le_right _ _⟩
  · rw [capOne]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hp small.le (by norm_num : (1:ℝ) ≤ 65/32)

/-- The table at the attained reference remains valid on this same clipped
budget. Its actual next cap, used by the fixed first-edge schedule, is h. -/
theorem EndpointReferenceTable.native_first_grid
    {A : BufferedScalarAtlas idx n M} {B : PhysicalTransferBlocks A}
    {c : idx → CriticalEmbedding.E n} {s : {a : ℝ // 0 < a}}
    {F : M → CriticalEmbedding.E (criticalDim n)}
    (request common : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (guard : ℝ) (hg : 0 < guard) :
    let paid := nativeFirstGridBudget A B request common guard hg
    let h := installedQuarticAmplitude A B paid guard hg
    ∀ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ paid r) → h ≤ tail 0 → h ≤ tail 1 →
    EndpointReferenceTable A B c s F tail guard hg →
    let clipped := fun r ↦ min (min (tail r) (common r)) h
    installedQuarticAmplitude A B clipped guard hg = h ∧
      EndpointReferenceTable A B c s F clipped guard hg ∧
      finiteExitCap A B clipped guard hg 1 = h ∧
      h^(65/32:ℝ) ≤ finiteExitCap A B clipped guard hg 1 := by
  intro paid h tail bounded first next table clipped
  obtain ⟨_,_,_,same,_,capOne,successor⟩ :=
    nativeFirstGridBudget_clip A B request common req pos guard hg tail bounded first next
  refine ⟨same,?_,capOne,successor⟩
  intro r t u positive limit
  have under (k : ℕ) : clipped k ≤ tail k := (min_le_left _ _).trans (min_le_left _ _)
  exact table r t u positive
    (limit.trans (finiteExitCap_mono A B clipped tail guard hg under (r+1)))

/-- Retain the very same physical first edge when its endpoint budget is
restricted. Only its entry field reads the old cap; all original strain,
position, width and movement receipts are reused on the original p and q. -/
theorem first_physical_step_on_native_grid
    {A : BufferedScalarAtlas idx n M} {B : PhysicalTransferBlocks A}
    {c : idx → CriticalEmbedding.E n} {s : {a : ℝ // 0 < a}} {hs : (s:ℝ) ≤ 1}
    {g : Reference.Draft.Metric n M} {F : M → CriticalEmbedding.E (criticalDim n)}
    {μ : ℝ} {β previous : ℕ → ℝ}
    (request common : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (guard : ℝ) (hg : 0 < guard) :
    let paid := nativeFirstGridBudget A B request common guard hg
    let h := installedQuarticAmplitude A B paid guard hg
    ∀ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ paid r) → h ≤ tail 0 → h ≤ tail 1 →
    let clipped := fun r ↦ min (min (tail r) (common r)) h
    ∀ {p q : PhysicalIterationState (n:=n) (M:=M)},
      PhysicalFiniteStep A c s hs B.block g F μ β previous guard 0 p q → p.amplitude = h →
      PhysicalFiniteStep A c s hs B.block g F μ β
        (finiteExitCap A B clipped guard hg) guard 0 p q ∧
      q.amplitude ≤ finiteExitCap A B clipped guard hg 1 := by
  intro paid h tail bounded first next clipped p q step installed
  obtain ⟨_,_,_,_,capZero,_,successor⟩ :=
    nativeFirstGridBudget_clip A B request common req pos guard hg tail bounded first next
  have entered : p.amplitude ≤ finiteExitCap A B clipped guard hg 0 :=
    (installed.trans capZero.symm).le
  have advanced : q.amplitude ≤ finiteExitCap A B clipped guard hg 1 := by
    rw [step.amplitude,installed]
    exact successor
  exact ⟨⟨step.input,entered,step.low,step.amplitude,step.exponent,step.value,step.correction⟩,advanced⟩

#print axioms nativeFirstGridBudget_bounds
#print axioms nativeFirstGridBudget_entrance
#print axioms nativeFirstGridBudget_clip
#print axioms EndpointReferenceTable.native_first_grid
#print axioms first_physical_step_on_native_grid

end CriticalEmbedding.Endpoint
end
