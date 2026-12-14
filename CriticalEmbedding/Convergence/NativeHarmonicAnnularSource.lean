import CriticalEmbedding.Convergence.NativeHarmonicKernelInput

/-!
# Signed stress rows on the annuli of a single visit

The order and width charge are uniform in the annulus. The zeroth
weight gives the global smooth pair by the zero germ off the mask.
The positive weights use the purchased rows on the original annuli.
-/

noncomputable section
open Set Function Filter Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.Convergence
open CriticalEmbedding.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

private theorem native_harmonic_extend_jet
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U body : Set X} {f : X → V} {d : Pos} {m : ℕ} {price : ℝ}
    (op : IsOpen U) (closed : IsClosed body) (sub : body ⊆ U)
    (off : ∀ z ∉ body, f z = 0) (jet : ForcingJet m d U U f price) :
    ForcingJet m d univ univ f price := by
  have zero : ForcingJet m d bodyᶜ bodyᶜ f 0 :=
    ForcingJet.congr closed.isOpen_compl Subset.rfl ForcingJet.zero (fun z hz ↦ off z hz)
  have smooth : ContDiffOn ℝ ∞ f univ := by
    intro z _
    by_cases hit : z ∈ U
    · exact (jet.smooth.contDiffAt (op.mem_nhds hit)).contDiffWithinAt
    · have outside : z ∈ bodyᶜ := fun hz ↦ hit (sub hz)
      exact (zero.smooth.contDiffAt (closed.isOpen_compl.mem_nhds outside)).contDiffWithinAt
  refine ⟨smooth,smooth.of_le (by simp),jet.budget.2.1,?_⟩
  intro k hk z _
  by_cases hit : z ∈ U
  · exact jet.budget.2.2 k hk z hit
  · exact (zero.budget.2.2 k hk z (fun hz ↦ hit (sub hz))).trans jet.budget.2.1

/-- Changing to the physical harmonic width costs at most the fixed
factor per derivative. No price depends on the chosen annulus. -/
theorem IntegerReturnInput.native_harmonic_at_width
    {Ω O body : Set X} {ell d : Pos} {N m : ℕ} {price B : ℝ}
    {T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)}
    (input : IntegerReturnInput Ω O body (ell:ℝ) N price T) (inside : O ⊆ Ω)
    (nonneg : 0 ≤ price) (hm : m ≤ N) (one : 1 ≤ B) (width : (d:ℝ) ≤ B*(ell:ℝ)) :
    ForcingJet m d O O T.1 (B^m*price) ∧ ForcingJet m d O O T.2 (B^m*price) := by
  have realRow : ForcingJet N ell Ω O T.1 price :=
    ⟨input.1,input.1.of_le (by simp),nonneg,fun k hk z hz ↦ (input.2.2.2 k hk z hz).1⟩
  have imagRow : ForcingJet N ell Ω O T.2 price :=
    ⟨input.2.1,input.2.1.of_le (by simp),nonneg,fun k hk z hz ↦ (input.2.2.2 k hk z hz).2⟩
  have ratio : max 1 ((d:ℝ)/(ell:ℝ)) ≤ B := max_le one ((div_le_iff₀ ell.property).mpr width)
  have fee := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) ratio m) nonneg
  exact ⟨(realRow.change_width (v:=d) hm inside Subset.rfl).increase fee,
    (imagRow.change_width (v:=d) hm inside Subset.rfl).increase fee⟩

#print axioms IntegerReturnInput.native_harmonic_at_width

/-- Read the paid real and imaginary components of the *same* stress
on every annulus. The width used to define the annuli stays fixed when
the harmonic width changes. -/
theorem native_harmonic_annular_rows
    {Ω U body : Set X} {ell d : Pos} {N m P : ℕ} {price B : ℝ}
    {T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)}
    (c : X) (d₂ : Pos) (op : IsOpen U) (inside : U ⊆ Ω)
    (closed : IsClosed body) (sub : body ⊆ U)
    (off : ∀ z ∉ body, T.1 z = 0 ∧ T.2 z = 0)
    (nonneg : 0 ≤ price) (hm : m ≤ N) (one : 1 ≤ B) (width : (d:ℝ) ≤ B*(ell:ℝ))
    (paid : ∀ p ≤ P, ∀ R : ℝ, 0 < R → ∀ O : Set X, IsOpen O → O ⊆ U →
      (p = 0 ∨ ∀ z ∈ O, R ≤ ‖(d₂:ℝ)⁻¹ • (z-c)‖) →
      IntegerReturnInput Ω O body (ell:ℝ) N (price/R^p) T) :
    let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
    let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
    let raw := fun z ↦ Complex.ofRealCLM.comp (T.1 z) + Complex.I • (Complex.ofRealCLM.comp (T.2 z))
    let fee := ‖re‖*(B^m*price) + ‖im‖*(B^m*price)
    IntegerReturnInput univ univ body (d:ℝ) m (B^m*price) T ∧
    ∀ p ≤ P, ∀ R : ℝ, 0 < R → ∀ O : Set X, IsOpen O → O ⊆ U →
      (p = 0 ∨ ∀ z ∈ O, R ≤ ‖(d₂:ℝ)⁻¹ • (z-c)‖) →
      ForcingJet m d O O raw (fee/R^p) := by
  intro re im raw fee
  constructor
  · have full : IntegerReturnInput Ω U body (ell:ℝ) N price T := by
      simpa only [pow_zero,div_one] using paid 0 (Nat.zero_le P) 1 one_pos U op Subset.rfl (Or.inl rfl)
    have jets := full.native_harmonic_at_width inside nonneg hm one width
    have a := native_harmonic_extend_jet op closed sub (fun z hz ↦ (off z hz).1) jets.1
    have b := native_harmonic_extend_jet op closed sub (fun z hz ↦ (off z hz).2) jets.2
    exact ⟨a.smooth,b.smooth,fun z _ hz ↦ off z hz,
      fun k hk z hz ↦ ⟨a.budget.2.2 k hk z hz,b.budget.2.2 k hk z hz⟩⟩
  intro p hp R pos O opened small away
  have jets := (paid p hp R pos O opened small away).native_harmonic_at_width
    (small.trans inside) (div_nonneg nonneg (pow_nonneg pos.le _)) hm one width
  have both := ForcingJet.add opened Subset.rfl
    (ForcingJet.linear opened Subset.rfl re jets.1)
    (ForcingJet.linear opened Subset.rfl im jets.2)
  have same : raw = (re ∘ T.1) + (im ∘ T.2) := by
    funext z
    apply ContinuousLinearMap.ext
    intro q
    rfl
  rw [same]
  simpa only [fee,add_div,mul_div_assoc] using both

#print axioms native_harmonic_annular_rows

/-- A signed annular purchase supplies the actual projected seed and the
raw jet on every required annulus. The two quadratures keep the original
point, kernel, mask support and normalization by one half. -/
theorem native_harmonic_annular_source
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω U body : Set X} {ell d : Pos} {N m P : ℕ} {price B : ℝ}
    {T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)}
    (c : X) (d₂ : Pos) (op : IsOpen U) (inside : U ⊆ Ω)
    (compact : IsCompact body) (sub : body ⊆ U)
    (off : ∀ z ∉ body, T.1 z = 0 ∧ T.2 z = 0)
    (nonneg : 0 ≤ price) (hm : m ≤ N) (one : 1 ≤ B) (width : (d:ℝ) ≤ B*(ell:ℝ))
    (paid : ∀ p ≤ P, ∀ R : ℝ, 0 < R → ∀ O : Set X, IsOpen O → O ⊆ U →
      (p = 0 ∨ ∀ z ∈ O, R ≤ ‖(d₂:ℝ)⁻¹ • (z-c)‖) →
      IntegerReturnInput Ω O body (ell:ℝ) N (price/R^p) T)
    (metric : X → S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] Y)
    (moving : ContDiffOn ℝ ∞ (fun z ↦ metricKernelProjection (metric z) (row z)) U) :
    let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
    let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
    let raw := fun z ↦ Complex.ofRealCLM.comp (T.1 z) + Complex.I • (Complex.ofRealCLM.comp (T.2 z))
    let fee := ‖re‖*(B^m*price) + ‖im‖*(B^m*price)
    let K := (row c).ker
    let x := fun y : X ↦ c+(d:ℝ) • y
    let proj := fun z ↦ metricKernelProjection (metric z) (row z)
    (∀ p ≤ P, ∀ R : ℝ, 0 < R → ∀ O : Set X, IsOpen O → O ⊆ U →
      (p = 0 ∨ ∀ z ∈ O, R ≤ ‖(d₂:ℝ)⁻¹ • (z-c)‖) →
      ForcingJet m d O O raw (fee/R^p)) ∧
    ∃ u v : SchwartzMap X (StrongDual ℝ K),
      (∀ y (q : K), u y q = T.1 (x y) (proj (x y) q.val)/2 ∧
        v y q = T.2 (x y) (proj (x y) q.val)/2) ∧
      let seed := nativeHarmonicComplexSeed u v
      (∀ y (q : K), seed y q = raw (x y) (proj (x y) q.val)/2) ∧
      tsupport seed ⊆ x ⁻¹' body ∧
      ∀ θ : X → ℝ, (∀ z ∈ body, θ z = 1) → ∀ y, θ (x y) • seed y = seed y := by
  intro re im raw fee K x proj
  obtain ⟨input,annular⟩ := native_harmonic_annular_rows c d₂ op inside compact.isClosed sub
    off nonneg hm one width paid
  obtain ⟨u,v,parts,read,support,gate⟩ :=
    input.native_harmonic_kernel compact op sub metric row moving c
  exact ⟨annular,u,v,parts,read,support,gate⟩

#print axioms native_harmonic_annular_source

end CriticalEmbedding.Convergence
