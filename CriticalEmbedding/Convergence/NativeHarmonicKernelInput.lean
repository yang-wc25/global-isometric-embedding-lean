import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

/-!
# The kernel seed of an observed pair of stress rows

The two stress fields are already global in the owner's coordinates.
Their support is contained in the transported cell, but the metric
projection only needs to be smooth on the purchased open buffer.
At the registered width the weighted jets become unit-scale jets.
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

private theorem native_harmonic_affine_jet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : ℕ} {d : Pos} {f : X → Y} {C : ℝ}
    (jet : ForcingJet N d univ univ f C) (c : X) (m : ℕ) (hm : m ≤ N) (O : Set X) :
    ForcingJet m ⟨1,one_pos⟩ O O (fun y ↦ f (c+(d:ℝ) • y)) C := by
  have affine : ContDiff ℝ ∞ (fun y : X ↦ c+(d:ℝ) • y) :=
    contDiff_const.add (contDiff_id.const_smul (d:ℝ))
  have regular : ContDiffOn ℝ ∞ (fun y : X ↦ f (c+(d:ℝ) • y)) O :=
    jet.smooth.comp affine.contDiffOn (fun _ _ ↦ mem_univ _)
  refine ⟨regular,regular.of_le (by simp),jet.budget.2.1,?_⟩
  intro k hk y _
  have scale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f c
    (inv_ne_zero d.property.ne') k y
  simp only [inv_inv] at scale
  change (1:ℝ)^k * ‖iteratedFDeriv ℝ k (fun z ↦ f (c+(d:ℝ) • z)) y‖ ≤ C
  rw [one_pow,one_mul,scale,norm_smul,Real.norm_of_nonneg (pow_nonneg d.property.le _)]
  exact jet.budget.2.2 k (hk.trans hm) _ (mem_univ _)

/-- Both observed stress components enter the complex reading on the
same chart, before the factor one half and the moving projection. -/
theorem IntegerReturnInput.native_harmonic_raw
    {body : Set X} {d : Pos} {N : ℕ} {price : ℝ}
    {T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)}
    (input : IntegerReturnInput univ univ body (d:ℝ) N price T) (nonneg : 0 ≤ price)
    (c : X) (m : ℕ) (hm : m ≤ N) (O : Set X) :
    let x := fun y : X ↦ c+(d:ℝ) • y
    let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
    let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
    let raw := fun z ↦ Complex.ofRealCLM.comp (T.1 z) + Complex.I • (Complex.ofRealCLM.comp (T.2 z))
    ForcingJet m ⟨1,one_pos⟩ O O (raw ∘ x) (‖re‖*price + ‖im‖*price) := by
  intro x re im raw
  have left : ForcingJet N d univ univ T.1 price :=
    ⟨input.1,input.1.of_le (by simp),nonneg,fun k hk y hy ↦ (input.2.2.2 k hk y hy).1⟩
  have right : ForcingJet N d univ univ T.2 price :=
    ⟨input.2.1,input.2.1.of_le (by simp),nonneg,fun k hk y hy ↦ (input.2.2.2 k hk y hy).2⟩
  have both := ForcingJet.add isOpen_univ Subset.rfl
    (ForcingJet.linear isOpen_univ Subset.rfl re left)
    (ForcingJet.linear isOpen_univ Subset.rfl im right)
  have same : raw = (re ∘ T.1) + (im ∘ T.2) := by
    funext z
    apply ContinuousLinearMap.ext
    intro q
    rfl
  rw [same]
  exact native_harmonic_affine_jet both c m hm O

private theorem native_harmonic_schwartz_pullback
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : X) (d : Pos) {body U : Set X}
    (compact : IsCompact body) (opened : IsOpen U) (sub : body ⊆ U)
    (read : X → V) (regular : ContDiffOn ℝ ∞ read U)
    (off : ∀ z ∉ body, read z = 0) :
    ∃ f : SchwartzMap X V, ∀ y, f y = read (c+(d:ℝ) • y) := by
  have supported : tsupport read ⊆ body := by
    refine closure_minimal ?_ compact.isClosed
    intro z hz
    by_contra outside
    exact hz (off z outside)
  have global : ContDiff ℝ ∞ read := by
    apply contDiff_iff_contDiffAt.2
    intro z
    by_cases here : z ∈ U
    · exact regular.contDiffAt (opened.mem_nhds here)
    · have exterior : z ∉ tsupport read := fun hz ↦ here (sub (supported hz))
      have zero : ContDiffAt ℝ ∞ (0 : X → V) z := contDiffAt_const
      exact zero.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp exterior)
  let affine : X ≃ₜ X :=
    (Homeomorph.smulOfNeZero (d:ℝ) d.property.ne').trans (Homeomorph.addLeft c)
  have support : HasCompactSupport read :=
    compact.of_isClosed_subset (isClosed_tsupport read) supported
  have finite : HasCompactSupport (fun y : X ↦ read (c+(d:ℝ) • y)) :=
    support.comp_homeomorph affine
  have reg : ContDiff ℝ ∞ (fun y : X ↦ read (c+(d:ℝ) • y)) :=
    global.comp (contDiff_const.add (contDiff_id.const_smul (d:ℝ)))
  exact ⟨finite.toSchwartzMap reg,fun _ ↦ rfl⟩

private theorem native_harmonic_real_kernel
    (K : Submodule ℝ S) (c : X) (d : Pos) {body U : Set X}
    (compact : IsCompact body) (opened : IsOpen U) (sub : body ⊆ U)
    (proj : X → S →L[ℝ] S) (moving : ContDiffOn ℝ ∞ proj U)
    (T : X → StrongDual ℝ S) (smooth : ContDiffOn ℝ ∞ T univ)
    (off : ∀ z ∉ body, T z = 0) :
    ∃ f : SchwartzMap X (StrongDual ℝ K), ∀ (y : X) (q : K),
      let z := c+(d:ℝ) • y
      f y q = T z (proj z q.val)/2 := by
  let read : X → StrongDual ℝ K := fun z ↦ (1/2:ℝ) • (T z).comp ((proj z).comp K.subtypeL)
  have vanishes : ∀ z ∉ body, read z = 0 := by
    intro z outside
    apply ContinuousLinearMap.ext
    intro q
    simp [read,off z outside]
  have restrict : ContDiffOn ℝ ∞ (fun z ↦ (proj z).comp K.subtypeL) U :=
    moving.clm_comp contDiffOn_const
  have regular : ContDiffOn ℝ ∞ read U :=
    ((smooth.mono (subset_univ U)).clm_comp restrict).const_smul (1/2:ℝ)
  obtain ⟨f,eq⟩ := native_harmonic_schwartz_pullback c d compact opened sub read regular vanishes
  refine ⟨f,?_⟩
  intro y q z
  rw [eq y]
  change (1/2:ℝ)*T z (proj z q.val) = _
  rw [one_div,inv_mul_eq_div]

/-- Use the real-linear inclusions into complex functionals on the
same kernel, with no complex structure required on the kernel. -/
def nativeHarmonicComplexSeed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u v : SchwartzMap X (StrongDual ℝ V)) : SchwartzMap X (V →L[ℝ] ℂ) :=
  let post := SchwartzMap.postcompCLM (𝕜 := ℝ) (E := X) (F := StrongDual ℝ V) (G := V →L[ℝ] ℂ)
  let re := (ContinuousLinearMap.compL ℝ V ℝ ℂ) Complex.ofRealCLM
  let im := (ContinuousLinearMap.compL ℝ V ℝ ℂ) (Complex.I • Complex.ofRealCLM)
  post (by with_unfolding_all exact re) u + post (by with_unfolding_all exact im) v

theorem nativeHarmonicComplexSeed_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u v : SchwartzMap X (StrongDual ℝ V)) (y : X) (q : V) :
    nativeHarmonicComplexSeed u v y q = (u y q : ℂ)+Complex.I*(v y q : ℂ) := rfl

#print axioms nativeHarmonicComplexSeed_apply

/-- Project the full observed stress at the physical point onto the
moving kernel and restrict to the kernel at the center. The two real
Schwartz functions and the complex seed use the same signed pair. -/
theorem IntegerReturnInput.native_harmonic_kernel
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {body U : Set X} {d : Pos} {N : ℕ} {price : ℝ}
    {T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)}
    (input : IntegerReturnInput univ univ body (d:ℝ) N price T)
    (compact : IsCompact body) (opened : IsOpen U) (sub : body ⊆ U)
    (metric : X → S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] Y)
    (moving : ContDiffOn ℝ ∞ (fun z ↦ metricKernelProjection (metric z) (row z)) U) (c : X) :
    let K := (row c).ker
    let x := fun y : X ↦ c+(d:ℝ) • y
    ∃ u v : SchwartzMap X (StrongDual ℝ K),
      (∀ y (q : K),
        let p := metricKernelProjection (metric (x y)) (row (x y)) q.val
        u y q = T.1 (x y) p/2 ∧ v y q = T.2 (x y) p/2) ∧
      let seed := nativeHarmonicComplexSeed u v
      (∀ y (q : K),
        let p := metricKernelProjection (metric (x y)) (row (x y)) q.val
        seed y q = ((T.1 (x y) p : ℂ)+Complex.I*(T.2 (x y) p : ℂ))/2) ∧
      tsupport seed ⊆ x ⁻¹' body ∧
      ∀ θ : X → ℝ, (∀ z ∈ body, θ z = 1) → ∀ y, θ (x y) • seed y = seed y := by
  intro K x
  let proj := fun z ↦ metricKernelProjection (metric z) (row z)
  obtain ⟨u,hu⟩ := native_harmonic_real_kernel K c d compact opened sub proj moving T.1
    input.1 (fun z hz ↦ (input.2.2.1 z (mem_univ z) hz).1)
  obtain ⟨v,hv⟩ := native_harmonic_real_kernel K c d compact opened sub proj moving T.2
    input.2.1 (fun z hz ↦ (input.2.2.1 z (mem_univ z) hz).2)
  refine ⟨u,v,fun y q ↦ ⟨hu y q,hv y q⟩,?_⟩
  intro seed
  have exactRead (y : X) (q : K) :
      seed y q = ((T.1 (x y) (proj (x y) q.val) : ℂ)+
        Complex.I*(T.2 (x y) (proj (x y) q.val) : ℂ))/2 := by
    change nativeHarmonicComplexSeed u v y q = _
    rw [nativeHarmonicComplexSeed_apply,hu y q,hv y q]
    dsimp only [x]
    push_cast
    ring
  have zero (y : X) (hy : x y ∉ body) : seed y = 0 := by
    obtain ⟨left,right⟩ := input.2.2.1 (x y) (mem_univ _) hy
    apply ContinuousLinearMap.ext
    intro q
    rw [exactRead,left,right]
    simp
  have support : tsupport seed ⊆ x ⁻¹' body := by
    have cont : Continuous x := continuous_const.add (continuous_id.const_smul (d:ℝ))
    refine closure_minimal ?_ (compact.isClosed.preimage cont)
    intro y hy
    by_contra outside
    exact hy (zero y outside)
  refine ⟨exactRead,support,?_⟩
  intro θ flat y
  by_cases inside : x y ∈ body
  · rw [flat _ inside,one_smul]
  · rw [zero y inside]
    apply ContinuousLinearMap.ext
    intro q
    change θ (x y) • (0 : ℂ) = 0
    exact smul_zero _

#print axioms IntegerReturnInput.native_harmonic_raw
#print axioms IntegerReturnInput.native_harmonic_kernel

end CriticalEmbedding.Convergence
end
