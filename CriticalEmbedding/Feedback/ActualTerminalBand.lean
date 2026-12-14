import CriticalEmbedding.Feedback.ActualTerminalFirstSplit

/-! Keep the original edge indices when separating early clocks and the
late correction. The first edge occurs in both sums with different rows. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence CriticalEmbedding.Phase1
open CriticalEmbedding.Installation CriticalEmbedding.Endpoint.PrimaryGaussianTransport

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h depth : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Q" => CriticalEmbedding.E h
local notation "Edges" => Fin (depth+1)

/-- Retain the original solver's profiles on one side of the cut.
The second band starts strictly after the cut. -/
def registeredTerminalBand {V : Type*} [Zero V] (stop : ℕ) (late : Bool)
    (f : Edges → V) (i : Edges) : V :=
  if i.val ≤ stop then (if late then 0 else f i) else (if late then f i else 0)

#print axioms registeredTerminalBand

private def terminalBandFields (stop : ℕ) (f : Edges → M → Y)
    (u w : M → Y) (late : Bool) (i : Edges) : M → Y :=
  if i = 0 then (if late then w else u) else registeredTerminalBand stop late f i

private theorem terminal_band_fields (stop : ℕ) (f : Edges → M → Y)
    (u w : M → Y) (K : ℕ → Set M) (head : f 0 = u+w)
    (sf : ∀ i, ContMDiff IM IY ∞ (f i)) (su : ContMDiff IM IY ∞ u) (sw : ContMDiff IM IY ∞ w)
    (kf : ∀ i, tsupport (f i) ⊆ K i.val) (ku : tsupport u ⊆ K 0) (kw : tsupport w ⊆ K 0) :
    let fields := terminalBandFields stop f u w
    (∑ i, f i) = (∑ i, fields false i) + (∑ i, fields true i) ∧
      ∀ late i, ContMDiff IM IY ∞ (fields late i) ∧ tsupport (fields late i) ⊆ K i.val := by
  intro fields
  constructor
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = 0
    · subst i
      simpa [fields,terminalBandFields] using head
    by_cases early : i.val ≤ stop <;> simp [fields,terminalBandFields,registeredTerminalBand,hi,early]
  intro late i
  by_cases hi : i = 0
  · subst i
    cases late
    · simpa [fields,terminalBandFields] using And.intro su ku
    · simpa [fields,terminalBandFields] using And.intro sw kw
  have empty : ContMDiff IM IY ∞ (0 : M → Y) ∧ tsupport (0 : M → Y) ⊆ K i.val :=
    ⟨contMDiff_const,by simp [tsupport_zero]⟩
  have live := And.intro (sf i) (kf i)
  cases late <;> by_cases early : i.val ≤ stop <;>
    simp only [fields,terminalBandFields,registeredTerminalBand,if_neg hi,early,if_true,if_false,
      Bool.false_eq_true] <;> first | exact empty | exact live

private theorem terminal_band_sum_support
    (e : OpenPartialHomeomorph M X) (gate : ℕ → X → ℝ)
    (compact : HasCompactSupport (gate depth)) (inside : tsupport (gate depth) ⊆ e.target)
    (nested : ∀ i < depth, tsupport (gate i) ⊆ tsupport (gate (i+1)))
    (u : Edges → M → Y) (ku : ∀ i, tsupport (u i) ⊆ e.symm '' tsupport (gate i.val)) :
    tsupport (∑ i, u i) ⊆ e.symm '' tsupport (gate depth) := by
  have last (i k : ℕ) (le : i ≤ k) (bound : k ≤ depth) :
      tsupport (gate i) ⊆ tsupport (gate k) := by
    induction k, le using Nat.le_induction with
    | base => exact Subset.rfl
    | succ k _ ih => exact (ih (by omega)).trans (nested k bound)
  have cp : IsCompact (tsupport (gate depth)) := compact
  apply closure_minimal _ (cp.image_of_continuousOn (e.symm.continuousOn.mono inside)).isClosed
  intro z hz
  by_contra off
  apply hz
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  exact image_eq_zero_of_notMem_tsupport (fun hit =>
    off (Set.image_mono (last i.val depth (Nat.le_of_lt_succ i.isLt) le_rfl) (ku i hit)))

/-- The first forced edge is split on the same chart. Each later
homogeneous edge goes to exactly one of the two bands. All represented
fields stay inside their own gate, including the two first-edge parts. -/
theorem registered_terminal_split_bands (stop : ℕ)
    (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (e : OpenPartialHomeomorph M X) (good : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ u : S, u ≠ 0 → 0 < met u u) {μ : ℝ} (nonzero : μ ≠ 0)
    (c : X) (d : ℝ) (β : Fin 2 → StrongDual ℝ X) (carrier : X → ℂ)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q)
    (gate : ℕ → X → ℝ) (A B : Edges → SchwartzMap X ℂ)
    (a b : Edges → SchwartzMap X (StrongDual ℝ X))
    (R I E₁ E₂ T₁ T₂ : X → StrongDual ℝ S)
    {Ω Z : Set X} (op : IsOpen Ω) (inside : Ω ⊆ e.target)
    (compact : ∀ i, HasCompactSupport (gate i)) (held : ∀ i, tsupport (gate i) ⊆ Ω)
    (nested : ∀ i < depth, tsupport (gate i) ⊆ tsupport (gate (i+1)))
    (eq : ∀ x ∈ Ω, R x = E₁ x + T₁ x ∧ I x = E₂ x + T₂ x)
    (off : ∀ x ∈ Ω, x ∉ tsupport (gate 0) → T₁ x = 0 ∧ T₂ x = 0)
    (phase : ContDiffOn ℝ ∞ carrier Ω) (reg : ContDiffOn ℝ ∞ (gate 0) Ω)
    (left : ContDiffOn ℝ ∞ T₁ Ω) (right : ContDiffOn ℝ ∞ T₂ Ω)
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {p : ℕ}
    (U V : Edges → M → Y) (su : ∀ i, ContMDiff IM IY ∞ (U i)) (sv : ∀ i, ContMDiff IM IY ∞ (V i))
    (ku : ∀ i, tsupport (U i) ⊆ e.symm '' tsupport (gate i.val))
    (kv : ∀ i, tsupport (V i) ⊆ e.symm '' tsupport (gate i.val)) :
    let G := F ∘ (e.symm : X → M)
    let cov := fun i => ordinaryReturnCovectors c d β carrier (A i) (B i) (a i) (b i)
    let first := fun (T : X → StrongDual ℝ S) (i : Edges) => if i = 0 then T else 0
    PhysicalSourceRowGeometry j μ G frame strength Ω Z ℓ Δ p cG G₀ R₀ R_B F₀ E₀ →
    (∀ i, RegisteredSlotRepresentatives j met μ G frame strength e Ω (gate i.val)
      (cov i) carrier (first R i) (first I i) (U i) (V i)) →
    ∃ u v : Bool → Edges → M → Y,
      (∑ i, U i) = (∑ i, u false i) + (∑ i, u true i) ∧
      (∑ i, V i) = (∑ i, v false i) + (∑ i, v true i) ∧
      ∀ late : Bool,
        let cols := fun i => ordinaryReturnCovectors c d β carrier
          (registeredTerminalBand stop late A i) (registeredTerminalBand stop late B i)
          (registeredTerminalBand stop late a i) (registeredTerminalBand stop late b i)
        let row₁ := if late then T₁ else E₁
        let row₂ := if late then T₂ else E₂
        (∀ i, ContMDiff IM IY ∞ (u late i)) ∧ (∀ i, ContMDiff IM IY ∞ (v late i)) ∧
        (∀ i, tsupport (u late i) ⊆ e.symm '' tsupport (gate i.val)) ∧
        (∀ i, tsupport (v late i) ⊆ e.symm '' tsupport (gate i.val)) ∧
        (∀ i, RegisteredSlotRepresentatives j met μ G frame strength e Ω (gate i.val)
          (cols i) carrier (first row₁ i) (first row₂ i) (u late i) (v late i)) ∧
        tsupport (∑ i, u late i) ⊆ e.symm '' tsupport (gate depth) ∧
        tsupport (∑ i, v late i) ⊆ e.symm '' tsupport (gate depth) := by
  intro G cov first geo reps
  have head : RegisteredSlotRepresentatives j met μ G frame strength e Ω (gate 0)
      (cov 0) carrier R I (U 0) (V 0) := by
    simpa only [first,if_pos rfl,Fin.val_zero] using reps 0
  obtain ⟨u,v,w,z,eu,ev,pu,pv,pw,pz,hu,hv,hw,hz,start,last⟩ :=
    registered_terminal_first_split F smooth e good j met positive nonzero c d β carrier
      frame strength (gate 0) (cov 0) R I E₁ E₂ T₁ T₂ op inside (compact 0) (held 0)
      eq off phase reg left right (U 0) (V 0) (su 0) (sv 0) (ku 0) (kv 0) geo head
  let K := fun i => e.symm '' tsupport (gate i)
  obtain ⟨real,r⟩ := terminal_band_fields stop U u w K eu su pu pw ku hu hw
  obtain ⟨imag,t⟩ := terminal_band_fields stop V v z K ev sv pv pz kv hv hz
  refine ⟨terminalBandFields stop U u w,terminalBandFields stop V v z,real,imag,?_⟩
  intro late cols row₁ row₂
  have total := terminal_band_sum_support (depth:=depth) e gate (compact depth)
    ((held depth).trans inside) nested
  refine ⟨fun i => (r late i).1,fun i => (t late i).1,fun i => (r late i).2,
    fun i => (t late i).2,?_,total _ (fun i => (r late i).2),total _ (fun i => (t late i).2)⟩
  intro i
  by_cases init : i = 0
  · subst i
    cases late
    · simpa [first,row₁,row₂,cols,registeredTerminalBand,terminalBandFields,cov] using start
    · simpa [first,row₁,row₂,cols,registeredTerminalBand,terminalBandFields] using last
  have live := reps i
  simp only [first,if_neg init] at live
  have empty := registered_terminal_empty_edge j met μ G frame strength e Ω (gate i.val) c d β carrier
  cases late <;> by_cases early : i.val ≤ stop <;>
    simp only [first,cols,terminalBandFields,registeredTerminalBand,if_neg init,early,if_true,if_false,
      Bool.false_eq_true] <;> first | exact empty | exact live

#print axioms registered_terminal_split_bands

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
