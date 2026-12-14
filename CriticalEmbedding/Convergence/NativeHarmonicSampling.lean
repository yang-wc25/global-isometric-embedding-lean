import CriticalEmbedding.Feedback.GroundCarrier

/-!
# Sampling a nonzero harmonic on the original purchased gates

The largest allowed width is the registered primary width. Reindexing
the local coordinate at any smaller width leaves the physical point
fixed. In particular the plateau germ, annulus and original two stress
fields can be reused without constructing another sequence of cutoffs.
-/

noncomputable section
open Set Filter Function Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Topology ContDiff
namespace CriticalEmbedding.Convergence
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}

/-- Choose this ceiling before the amplitude and all physical states. -/
def nativeHarmonicSamplingCap (β : ℝ) : ℝ := (1/2 : ℝ) ^ (1/β)

theorem native_harmonic_sampling_cap (β : ℝ) (positive : 0 < β) :
    0 < nativeHarmonicSamplingCap β ∧
      ∀ h : ℝ, 0 < h → h ≤ nativeHarmonicSamplingCap β → h^β ≤ 1/2 := by
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _,?_⟩
  intro h hh small
  have order := Real.rpow_le_rpow hh.le small positive.le
  unfold nativeHarmonicSamplingCap at order
  rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1/2),div_mul_cancel₀ _ positive.ne',
    Real.rpow_one] at order

/-- The integer is the absolute nonzero frequency. Both orientations
use this same width. The zero frequency is reserved for the mean. -/
def nativeHarmonicWidth (d : Pos) (k : ℕ) (hk : 0 < k) : Pos :=
  ⟨Real.sqrt (2*(d:ℝ)^2/(k:ℝ)),Real.sqrt_pos.mpr
    (div_pos (mul_pos (by norm_num) (sq_pos_of_pos d.2)) (Nat.cast_pos.mpr hk))⟩

theorem native_harmonic_width_sq (d : Pos) (k : ℕ) (hk : 0 < k) :
    (nativeHarmonicWidth d k hk : ℝ)^2 = 2*(d:ℝ)^2/(k:ℝ) :=
  Real.sq_sqrt (by positivity)

theorem native_harmonic_width_le_primary (d : Pos) (k : ℕ) (hk : 0 < k) :
    (nativeHarmonicWidth d k hk : ℝ) ≤ (registeredPrimaryWidth d : ℝ) := by
  apply (sq_le_sq₀ (nativeHarmonicWidth d k hk).2.le (registeredPrimaryWidth d).2.le).mp
  rw [native_harmonic_width_sq,registeredPrimaryWidth_sq]
  have one : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
  exact div_le_self (by positivity) one

theorem native_harmonic_width_one (d : Pos) :
    nativeHarmonicWidth d 1 (by decide) = registeredPrimaryWidth d := by
  apply Subtype.ext
  change Real.sqrt (2*(d:ℝ)^2/((1:ℕ):ℝ)) = Real.sqrt (2*(d:ℝ)^2)
  rw [Nat.cast_one,div_one]

theorem native_harmonic_width_two (d : Pos) :
    nativeHarmonicWidth d 2 (by decide) = d := by
  apply Subtype.ext
  change Real.sqrt (2*(d:ℝ)^2/((2:ℕ):ℝ)) = (d:ℝ)
  rw [show 2*(d:ℝ)^2/((2:ℕ):ℝ) = (d:ℝ)^2 by norm_num <;> ring,
    Real.sqrt_sq d.2.le]

/-- The same cutoff and the same physical point at every step of the
nested sequence, including the exterior alternative for the center. -/
theorem native_harmonic_gate {n : ℕ} (c : E n) (U : Set (E n)) (gate : ℕ → E n → ℝ)
    (d : Pos) (R : ℝ)
    (plateau : ∀ i, ∀ y : E n, c + (registeredPrimaryWidth d : ℝ) • y ∈ tsupport (gate i) →
      ‖y‖ < R → gate i =ᶠ[𝓝 (c + (registeredPrimaryWidth d : ℝ) • y)] fun _ ↦ 1)
    (annulus : c ∉ U → ∀ i, ∀ y : E n, c + (registeredPrimaryWidth d : ℝ) • y ∈ tsupport (gate i) →
      R ≤ ‖y‖) (k : ℕ) (hk : 0 < k) :
    let dₖ := nativeHarmonicWidth d k hk
    (c ∉ U → ∀ i, ∀ y : E n, c + (dₖ:ℝ) • y ∈ tsupport (gate i) → R ≤ ‖y‖) ∧
    (∀ i, ∀ y : E n, c + (dₖ:ℝ) • y ∈ tsupport (gate i) →
      ‖y‖ < R → gate i =ᶠ[𝓝 (c + (dₖ:ℝ) • y)] fun _ ↦ 1) := by
  intro dₖ
  let primary := registeredPrimaryWidth d
  let ratio : ℝ := (dₖ:ℝ)/(primary:ℝ)
  have pos : 0 < ratio := div_pos dₖ.2 primary.2
  have small : ratio ≤ 1 := (div_le_one primary.2).mpr (native_harmonic_width_le_primary d k hk)
  have physical (y : E n) : c + (registeredPrimaryWidth d : ℝ) • (ratio • y) = c + (dₖ:ℝ) • y := by
    rw [smul_smul]
    change c + ((primary:ℝ)*((dₖ:ℝ)/(primary:ℝ))) • y = _
    rw [mul_div_cancel₀ _ primary.2.ne']
  have norm (y : E n) : ‖ratio • y‖ ≤ ‖y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos]
    exact mul_le_of_le_one_left (norm_nonneg _) small
  constructor
  · intro out i y hit
    apply le_trans _ (norm y)
    apply annulus out i
    rw [physical]
    exact hit
  · intro i y hit tiny
    have atPoint : c + (registeredPrimaryWidth d : ℝ) • (ratio • y) ∈ tsupport (gate i) := by
      rw [physical]
      exact hit
    have germ := plateau i (ratio • y) atPoint ((norm y).trans_lt tiny)
    rw [physical] at germ
    exact germ

/-- The radial grid and the fine harmonic scales are both fixed by the
original amplitude. The quotient in the pullback costs at most two at
each of the four positive indices. -/
theorem native_harmonic_sampling {h x β : ℝ} (hh : 0 < h) (positive : 0 < β)
    (tiny : h ≤ nativeHarmonicSamplingCap β) :
    let b : Pos := ⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)⟩
    let δ := h^(x+2*β)
    let d : Pos := ⟨Real.sqrt δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)⟩
    (registeredPrimaryWidth d : ℝ) ≤ (b:ℝ) ∧
    ∀ k : ℕ, ∀ hk : 0 < k, k ≤ 4 →
      let dₖ := nativeHarmonicWidth d k hk
      (dₖ:ℝ) ≤ (b:ℝ) ∧ δ/(dₖ:ℝ)^2 = (k:ℝ)/2 ∧ δ/(dₖ:ℝ)^2 ≤ 2 := by
  intro b δ d
  have half := (native_harmonic_sampling_cap β positive).2 h hh tiny
  have base : (b:ℝ)^2 = h^x := Real.sq_sqrt (Real.rpow_nonneg hh.le _)
  have fine : (d:ℝ)^2 = δ := Real.sq_sqrt (Real.rpow_nonneg hh.le _)
  have product : δ = h^x*(h^β)^2 := by
    unfold δ
    rw [Real.rpow_add hh,show 2*β = β*((2:ℕ):ℝ) by norm_num <;> ring, Real.rpow_mul_natCast hh.le]
  have factor : 2*(h^β)^2 ≤ 1 := by
    have up := pow_le_pow_left₀ (Real.rpow_nonneg hh.le β) half 2
    linarith only [up]
  have primary : (registeredPrimaryWidth d : ℝ) ≤ (b:ℝ) := by
    apply (sq_le_sq₀ (registeredPrimaryWidth d).2.le b.2.le).mp
    rw [registeredPrimaryWidth_sq,fine,base,product,mul_left_comm]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hh.le _) factor
  refine ⟨primary,?_⟩
  intro k hk upper dₖ
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hd : 0 < δ := Real.rpow_pos_of_pos hh _
  have quotient : δ/(dₖ:ℝ)^2 = (k:ℝ)/2 := by
    rw [native_harmonic_width_sq,fine]
    field_simp <;> ring
  refine ⟨(native_harmonic_width_le_primary d k hk).trans primary,quotient,?_⟩
  rw [quotient]
  have bounded : (k:ℝ) ≤ 4 := by exact_mod_cast upper
  linarith only [bounded]

/-- No enlargement of either dual price occurs at a finer scale. Both
components retain the original germ and the original support. -/
theorem IntegerReturnInput.at_smaller_width
    {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {Ω Z K : Set (E n)} {b w price : ℝ} {N : ℕ}
    {T : (E n → StrongDual ℝ S) × (E n → StrongDual ℝ S)}
    (h : IntegerReturnInput Ω Z K b N price T) (hw : 0 < w) (fit : w ≤ b) :
    IntegerReturnInput Ω Z K w N price T := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro p hp z hz
  have both := h.2.2.2 p hp z hz
  have factor := pow_le_pow_left₀ hw.le fit p
  exact ⟨(mul_le_mul_of_nonneg_right factor (norm_nonneg _)).trans both.1,
    (mul_le_mul_of_nonneg_right factor (norm_nonneg _)).trans both.2⟩

/-- The registered nonzero source supplies the positive index, including
its signed orientation. An empty support cannot select a sampled width. -/
theorem RegisteredGridSpectrum.native_harmonic_index
    {κ idx Cut M : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (a : Fin G.count) (single : (mixedGridLabel G.labels a).support.card ≤ 1) :
    let c := mixedGridCell G.labels a
    let m := mixedGridLabel G.labels a
    ∃ l ∈ G.palette c, ∃ k : ℕ, 0 < k ∧ k ≤ i.val+2 ∧ k ≤ 4 ∧
      (m = Finsupp.single l (k:ℤ) ∨ m = -Finsupp.single l (k:ℤ)) ∧
      ∃ z ∈ G.body c, ∃ u v, foldedIntegerSource
        (L.forcing U V Z i (G.origin c) u v z) (Finsupp.single l (k:ℤ)) ≠ 0 := by
  intro c m
  have selected : m ∈ selectedReturnWordSet (G.palette c) (i.val+2)
      (G.body c) (L.forcing U V Z i (G.origin c)) := (mixedGridIndex G.labels a).2.property
  rcases registered_selected_harmonic (grade:=i) selected with
    many | ⟨l,used,w,lo,hi,limit,orientation,nonzero⟩
  · change m.support.card ≤ 1 at single
    omega
  · refine ⟨l,used,w.toNat,by omega,by omega,by omega,?_⟩
    rw [Int.toNat_of_nonneg (show 0 ≤ w by omega)]
    exact ⟨orientation,nonzero⟩

#print axioms native_harmonic_sampling_cap
#print axioms native_harmonic_width_one
#print axioms native_harmonic_width_two
#print axioms native_harmonic_gate
#print axioms native_harmonic_sampling
#print axioms IntegerReturnInput.at_smaller_width
#print axioms RegisteredGridSpectrum.native_harmonic_index

end CriticalEmbedding.Convergence
end
