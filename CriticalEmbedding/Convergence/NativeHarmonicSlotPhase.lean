import CriticalEmbedding.Feedback.ActualPrimaryCarrier
import CriticalEmbedding.Convergence.NativeHarmonicSampling

/-!
# The original slot and phase of a nonzero harmonic

The admitted word uses a letter in the purchased primary palette.
Its physical slot and its folded witness are kept when the doubled
solver is evaluated at the harmonic width. The installed wavelength
in the physical source is unchanged.
-/

noncomputable section
open Set Function Manifold IsManifold
open scoped ContDiff
namespace CriticalEmbedding.Convergence
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths Endpoint Correction.IntegerCarriers

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The primary palette can be that of the earlier weight. The nonzero
folded coefficient is always for the actual three current weights. -/
theorem RegisteredGridSpectrum.native_harmonic_slot
    {κ Cut : Type*} [DecidableEq κ] [Fintype Cut]
    {site : MixedPhysicalSite κ L n M}
    {raw U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum site U V Z i Cut) (a : Fin G.count)
    (single : (mixedGridLabel G.labels a).support.card ≤ 1)
    (cover : MixedPrimaryCover site raw) (o : L) (O : Set (E n))
    (admitted : mixedGridLabel G.labels a ∈
      integerPrimaryWords (fourierCellPrimaryPalette site raw cover o O) (i.val+2)) :
    let cell := mixedGridCell G.labels a
    let m := mixedGridLabel G.labels a
    ∃ slot : Fin raw.weight.count,
      let l := cover.primary slot
      l ∈ m.support ∧ l ∈ G.palette cell ∧
      (∃ z ∈ O, (site.chart o).symm z ∈
        (site.chart (cover.source slot)).symm '' cover.body slot) ∧
      ∃ k : ℕ, 0 < k ∧ k ≤ i.val+2 ∧ k ≤ 4 ∧
        (m = Finsupp.single l (k:ℤ) ∨ m = -Finsupp.single l (k:ℤ)) ∧
        ∃ z ∈ G.body cell, ∃ u v, foldedIntegerSource
          (site.forcing U V Z i (G.origin cell) u v z) (Finsupp.single l (k:ℤ)) ≠ 0 := by
  classical
  intro cell m
  obtain ⟨l,used,k,hk,order,upper,sign,hit⟩ := G.native_harmonic_index a single
  have present : l ∈ m.support := by
    have positive : 0 < (k:ℤ) := by exact_mod_cast hk
    rw [Finsupp.mem_support_iff]
    change mixedGridLabel G.labels a l ≠ 0
    rcases sign with eq|eq
    · rw [eq,Finsupp.single_eq_same]
      exact positive.ne'
    · rw [eq,Finsupp.neg_apply,Finsupp.single_eq_same]
      exact neg_ne_zero.mpr positive.ne'
  have member := (integerPrimaryWords_support_mass admitted).1 present
  unfold fourierCellPrimaryPalette at member
  obtain ⟨slot,footprint,same⟩ := Finset.mem_image.mp member
  refine ⟨slot,?_⟩
  dsimp only
  rw [same]
  exact ⟨present,used,(Finset.mem_filter.mp footprint).2,k,hk,order,upper,sign,hit⟩

#print axioms RegisteredGridSpectrum.native_harmonic_slot

variable [Fintype L] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Letter" => (ℕ⊕ℕ)
local notation "Pos" => {d : ℝ // 0 < d}

/-- Pulling the global phase through the original observation chart
does not change its value at a source point in that chart. -/
private theorem native_harmonic_phase_pullback
    {κ : Type*} [DecidableEq κ] (site : MixedPhysicalSite κ L n M)
    (phase : κ → M → ℝ) (wave : κ → ℝ) (m : κ →₀ ℤ)
    (origin owner : L) (z : X)
    (live : (site.chart owner).symm z ∈ (site.chart origin).source) :
    let actual := site.withMaterialPhases phase wave
    let y := site.chart origin ((site.chart owner).symm z)
    materialIntegerPhase m (actual.phase origin) (actual.wavelength origin) y =
      materialIntegerPhase m (actual.phase owner) (actual.wavelength owner) z := by
  intro actual y
  have value (l : κ) : actual.phase origin l y = actual.phase owner l z :=
    congrArg (phase l) ((site.chart origin).left_inv live)
  simp only [materialIntegerPhase,Finsupp.prod,value] <;> rfl

/-- On the whole original packet the positive orientation has exactly
the doubled solver character at the selected scale. On the transported
source the same identity holds in the chart used for the velocities. -/
theorem native_harmonic_slot_phase
    {site : MixedPhysicalSite Letter L n M} {count : ℕ}
    (src : Fin count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (later : Letter → ℝ) (d : Pos)
    (slot : Fin count) (owner origin : L) (c : X) (ξ : StrongDual ℝ X) (V : Set X)
    (sourceEq : (src slot).source = owner) (centerEq : (src slot).center = c)
    (frequencyEq : (src slot).frequency = ξ) (home : V ⊆ (src slot).body)
    (k : ℕ) (hk : 0 < k) :
    let phase := chargedPhaseRegister src other
    let wave := chargedWaveRegister count d later
    let actual := site.withMaterialPhases phase wave
    let key := (Sum.inl slot.val : Letter)
    let m := Finsupp.single key (k:ℤ)
    let scale := nativeHarmonicWidth d k hk
    let solver := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit ↦ fun z ↦ ξ (z-c)) (fun _ : Unit ↦ (scale:ℝ)^2)
    EqOn (materialIntegerPhase m (actual.phase owner) (actual.wavelength owner)) solver V ∧
      ∀ z ∈ V, (site.chart owner).symm z ∈ (site.chart origin).source →
        materialIntegerPhase m (actual.phase origin) (actual.wavelength origin)
          (site.chart origin ((site.chart owner).symm z)) = solver z := by
  intro phase wave actual key m scale solver
  have width : actual.wavelength owner key = (d:ℝ)^2 := by
    change chargedWaveRegister count d later (.inl slot.val) = _
    simp [chargedWaveRegister,slot.isLt]
  have size : registeredHarmonicScale (actual.wavelength owner key) (k:ℤ) = (scale:ℝ) := by
    rw [registeredHarmonicScale,width,Int.cast_natCast]
    rfl
  have same := registered_harmonic_phase key (k:ℤ) (by exact_mod_cast hk)
    (actual.phase owner) (actual.wavelength owner) (by rw [width]; exact sq_pos_of_pos d.property)
  change materialIntegerPhase m (actual.phase owner) (actual.wavelength owner) =
    materialIntegerPhase (Finsupp.single key (2:ℤ)) (actual.phase owner)
      (fun _ ↦ registeredHarmonicScale (actual.wavelength owner key) (k:ℤ) ^ 2) at same
  rw [size] at same
  have carrier := registered_actual_primary_carrier src other later scale slot owner c ξ V
    sourceEq centerEq frequencyEq home
  have matchSolver : EqOn (materialIntegerPhase m (actual.phase owner) (actual.wavelength owner))
      solver V := by
    intro z hz
    rw [same]
    refine Eq.trans ?_ (carrier hz)
    have support : (Finsupp.single key (2:ℤ)).support = {key} := by simp
    have charged : chargedWaveRegister count scale later key = (scale:ℝ)^2 := by
      simp [key,chargedWaveRegister,slot.isLt]
    change _ = materialIntegerPhase (Finsupp.single key (2:ℤ)) (actual.phase owner)
      (chargedWaveRegister count scale later) z
    simp only [materialIntegerPhase,Finsupp.prod,support,Finset.prod_singleton,charged]
  exact ⟨matchSolver,fun z hz seen ↦
    (native_harmonic_phase_pullback site phase wave m origin owner z seen).trans (matchSolver hz)⟩

#print axioms native_harmonic_slot_phase

end CriticalEmbedding.Convergence
end
