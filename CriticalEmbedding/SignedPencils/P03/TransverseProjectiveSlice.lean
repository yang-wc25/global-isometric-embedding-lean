import CriticalEmbedding.SignedPencils.P03.LinearPlaneTransversality
import CriticalEmbedding.SignedPencils.P03.CubicBadSheetElection
import GlobalEmbedding.Paper.RegularLevelLocalGraph

/-! # Regular slices of conic bad loci in a signed plane

Slice each ambient regular zero chart by the chosen frame and the actual
normalization functional. The radial vector splits off the normalization
equation at every zero. Countably many smooth charts of the expected
dimension cover precisely the normalized intersection.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Filter Topology
open GlobalEmbedding.Paper
open scoped ContDiff

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The derivative in the radial direction vanishes at a conic zero.
Only invariance of the zero germ along the line is needed. -/
theorem radial_fderiv_at_conic_zero
    (U : Set X) (hU : IsOpen U) (ρ : X → Z) (hρ : ContDiffOn ℝ ∞ ρ U)
    {x : X} (hx : x ∈ U) (hzero : ∀ t : ℝ, t ≠ 0 → ρ (t • x) = 0) :
    fderiv ℝ ρ x x = 0 := by
  let line : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have hone : line 1 = x := one_smul ℝ x
  have hd : HasFDerivAt ρ (fderiv ℝ ρ x) (line 1) := by
    rw [hone]
    exact ((hρ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hne : ({0}ᶜ : Set ℝ) ∈ 𝓝 1 := isClosed_singleton.isOpen_compl.mem_nhds one_ne_zero
  have he : ρ ∘ line =ᶠ[𝓝 1] (fun _ : ℝ => (0 : Z)) := by
    filter_upwards [hne] with t ht
    exact hzero t ht
  have h := (hd.comp (1 : ℝ) line.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : Z) (1 : ℝ)).congr_of_eventuallyEq he)
  simpa only [ContinuousLinearMap.comp_apply,hone,ContinuousLinearMap.zero_apply] using
    DFunLike.congr_fun h (1 : ℝ)

section OneChart

variable {k : ℕ} (T : (Fin k → ℝ) →L[ℝ] X) (l : StrongDual ℝ X) (U : Set X) (ρ : X → Z)

def normalizedPlaneZero : Set (Fin k → ℝ) := {w | T w ∈ U ∧ ρ (T w) = 0 ∧ l (T w) = 1}

private theorem local_normalizedPlaneZero_image (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hray : ∀ x ∈ U, ρ x = 0 → ∀ t : ℝ, t ≠ 0 → ρ (t • x) = 0)
    (htrans : ∀ w, w ≠ 0 → T w ∈ U → ρ (T w) = 0 →
      Function.Surjective ((fderiv ℝ ρ (T w)).comp T))
    (w : normalizedPlaneZero T l U ρ) :
    let m := k - (finrank ℝ Z + 1)
    ∃ (V : Set (Fin k → ℝ)) (A : Set (Fin m → ℝ)) (g : (Fin m → ℝ) → X),
      IsOpen V ∧ (w : Fin k → ℝ) ∈ V ∧ IsOpen A ∧ ContDiffOn ℝ ∞ g A ∧
      m + finrank ℝ Z + 1 = k ∧ g '' A = T '' (V ∩ normalizedPlaneZero T l U ρ) := by
  let m := k - (finrank ℝ Z + 1)
  let f := fun y : Fin k → ℝ => (ρ (T y),l (T y)-1)
  have hw : T w.val ∈ U ∧ ρ (T w.val) = 0 ∧ l (T w.val) = 1 := w.property
  have hwne : w.val ≠ 0 := fun hz => by simpa [hz] using hw.2.2
  let S := T ⁻¹' U
  have hs : IsOpen S := hU.preimage T.continuous
  have hf : ContDiffOn ℝ ∞ f S :=
    (hρ.comp T.contDiff.contDiffOn (fun _ hy => hy)).prodMk
      ((l.comp T).contDiff.contDiffOn.sub contDiffOn_const)
  have hz : f w.val = 0 := Prod.ext hw.2.1 (sub_eq_zero.mpr hw.2.2)
  let P := (fderiv ℝ ρ (T w.val)).comp T
  let η := l.comp T
  have hD : HasFDerivAt f (P.prod η) w.val :=
    ((((hρ.contDiffAt (hU.mem_nhds hw.1)).differentiableAt (by simp)).hasFDerivAt).comp
      w.val T.hasFDerivAt).prodMk (η.hasFDerivAt.sub_const 1)
  have hP := htrans w.val hwne hw.1 hw.2.1
  have hrad : P w.val = 0 := radial_fderiv_at_conic_zero U hU ρ hρ hw.1 (hray _ hw.1 hw.2.1)
  have hη : η w.val = 1 := hw.2.2
  have honto : Function.Surjective (fderiv ℝ f w.val) := by
    rw [hD.fderiv]
    rintro ⟨z,t⟩
    obtain ⟨y,hy⟩ := hP z
    refine ⟨y+(t-η y) • w.val,Prod.ext ?_ ?_⟩
    · change P (y+(t-η y) • w.val) = z
      simp [map_smul,hrad,show P y = z from hy]
    · change η (y+(t-η y) • w.val) = t
      rw [map_add,map_smul,hη,smul_eq_mul,mul_one]
      abel
  obtain ⟨hdim,V,A,g,hV,hwV,hVS,hA,_,hg,himage⟩ := regular_level_local_graph hs hf hw.1 hz honto
  have heq : finrank ℝ (fderiv ℝ f w.val).ker + (finrank ℝ Z + 1) = k := by
    simpa [Module.finrank_prod] using hdim
  have hm : finrank ℝ (Fin m → ℝ) = finrank ℝ (fderiv ℝ f w.val).ker := by
    rw [Module.finrank_fin_fun]
    dsimp [m]
    omega
  let e : (Fin m → ℝ) ≃L[ℝ] (fderiv ℝ f w.val).ker := ContinuousLinearEquiv.ofFinrankEq hm
  have hset : V ∩ f ⁻¹' {0} = V ∩ normalizedPlaneZero T l U ρ := by
    ext y
    constructor
    · rintro ⟨hy,hfy⟩
      have h : f y = 0 := hfy
      exact ⟨hy,hVS hy,congrArg Prod.fst h,sub_eq_zero.mp (congrArg Prod.snd h)⟩
    · rintro ⟨hy,_,h₁,h₂⟩
      exact ⟨hy,show f y = 0 from Prod.ext h₁ (sub_eq_zero.mpr h₂)⟩
  refine ⟨V,e ⁻¹' A,T ∘ g ∘ e,hV,hwV,hA.preimage e.continuous,
    T.contDiff.comp_contDiffOn (hg.comp e.contDiff.contDiffOn (fun _ hy => hy)),by
      change k - (finrank ℝ Z + 1) + finrank ℝ Z + 1 = k
      omega,?_⟩
  rw [Set.image_comp,Set.image_comp,Set.image_preimage_eq _ e.surjective,himage,hset]

/-- The actual ambient equation system of codimension c yields a countable
atlas of charts of dimension k-c-1 on the affine slice of the transverse
frame. Every chart lies in the normalized intersection. -/
theorem normalizedPlaneZero_countable_images (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hray : ∀ x ∈ U, ρ x = 0 → ∀ t : ℝ, t ≠ 0 → ρ (t • x) = 0)
    (htrans : ∀ w, w ≠ 0 → T w ∈ U → ρ (T w) = 0 →
      Function.Surjective ((fderiv ℝ ρ (T w)).comp T)) :
    let m := k - (finrank ℝ Z + 1)
    ∃ (S : Set (normalizedPlaneZero T l U ρ)) (A : S → Set (Fin m → ℝ))
      (g : S → (Fin m → ℝ) → X), S.Countable ∧
      (∀ i, IsOpen (A i) ∧ ContDiffOn ℝ ∞ (g i) (A i) ∧ m + finrank ℝ Z + 1 = k) ∧
      (⋃ i, g i '' A i) = T '' normalizedPlaneZero T l U ρ := by
  classical
  choose V A g ho hcenter hop hsm hdim him using
    local_normalizedPlaneZero_image T l U ρ hU hρ hray htrans
  obtain ⟨S,hS,hunion⟩ := TopologicalSpace.isOpen_iUnion_countable V ho
  refine ⟨S,fun i => A i.val,fun i => g i.val,hS,fun i => ⟨hop i.val,hsm i.val,hdim i.val⟩,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [him i.val] at hi
    exact (Set.image_mono inter_subset_right) hi
  · rintro ⟨w,hw,rfl⟩
    let p : normalizedPlaneZero T l U ρ := ⟨w,hw⟩
    have hmem : w ∈ ⋃ i ∈ S, V i := by
      rw [hunion]
      exact mem_iUnion.mpr ⟨p,hcenter p⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
    obtain ⟨his,hwi⟩ := mem_iUnion.mp hi
    apply mem_iUnion.mpr
    refine ⟨⟨i,his⟩,?_⟩
    rw [him i]
    exact ⟨w,⟨hwi,hw⟩,rfl⟩

end OneChart

universe v

/-- Restrict ambient conic regular equations to the actual signed sheet.
The covering input asserts only that a failed direction satisfies one
of those ambient systems. The smaller sliced charts and their strict
dimension bounds are constructed here. -/
theorem intrinsicCubicBadCharts_of_transverse_conic_equations
    {I E : Type*} {ι : Type v} [Countable ι]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (β : I → X) (mask : I → ℝ) {k r : ℕ} (τ : C.ker) (s : ℝ) (sheet : Set X)
    (P : ExactSignedProjectiveSheet W C τ s sheet r)
    (T : (Fin k → ℝ) →L[ℝ] X) (l : StrongDual ℝ X) (hell : P.ell = l.toLinearMap)
    (hplane : ∀ y ∈ P.U, P.φ y ∈ T.range) (hd : P.d + r*r + 1 = k)
    (F : ι → Type*) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (ρ : ∀ i, X → F i) (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (U i))
    (hray : ∀ i x, x ∈ U i → ρ i x = 0 → ∀ t : ℝ, t ≠ 0 → ρ i (t • x) = 0)
    (htrans : ∀ i w, w ≠ 0 → T w ∈ U i → ρ i (T w) = 0 →
      Function.Surjective ((fderiv ℝ (ρ i) (T w)).comp T))
    (hcodim : ∀ i, r*r < finrank ℝ (F i))
    (hcover : ∀ y ∈ P.U, allPairsCubicFailure W C (P.φ y) β mask →
      ∃ i, P.φ y ∈ U i ∧ ρ i (P.φ y) = 0) :
    ∃ J : Type v, Countable J ∧ Nonempty (IntrinsicCubicBadCharts W C β mask P.φ P.U J) := by
  classical
  choose S A g hS hreg him using fun i => normalizedPlaneZero_countable_images
    T l (U i) (ρ i) (hU i) (hρ i) (hray i) (htrans i)
  let J := Σ i, S i
  letI : ∀ i, Countable (S i) := fun i => (hS i).to_subtype
  refine ⟨J,inferInstance,⟨{
    m := fun j => k - (finrank ℝ (F j.1) + 1)
    Z := fun j => A j.1 j.2
    bad := fun j => g j.1 j.2
    differentiable := fun j => (hreg j.1 j.2).2.1.differentiableOn (by simp)
    dim_lt := ?_
    covers := ?_ }⟩⟩
  · intro j
    have hj := (hreg j.1 j.2).2.2
    have hc := hcodim j.1
    omega
  · intro y hy hb
    obtain ⟨i,hi,hzero⟩ := hcover y hy hb
    obtain ⟨w,hw⟩ := hplane y hy
    have hTw : T w = P.φ y := by with_unfolding_all exact hw
    have hn : l (P.φ y) = 1 := by
      have h := P.normalized y hy
      rw [hell] at h
      exact h
    have hx : P.φ y ∈ T '' normalizedPlaneZero T l (U i) (ρ i) := by
      refine ⟨w,?_,hTw⟩
      change T w ∈ U i ∧ ρ i (T w) = 0 ∧ l (T w) = 1
      rw [hTw]
      exact ⟨hi,hzero,hn⟩
    rw [← him i] at hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact ⟨⟨i,j⟩,hj⟩

/-- Choose a frame in any prescribed open family and slice all the
ambient conic systems on that same frame. The affine normalization may
be chosen after the frame and independently for each actual patch. -/
theorem exists_linearFrame_with_normalized_level_atlases
    {k : ℕ} {ι : Type v} [Countable ι] (F : ι → Type*)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, FiniteDimensional ℝ (F i)]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (ρ : ∀ i, X → F i)
    (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (U i))
    (hsub : ∀ i x, x ∈ U i → Function.Surjective (fderiv ℝ (ρ i) x))
    (p : ι → ℕ) (hcone : ∀ i (t : ℝ), t ≠ 0 → ∀ x, t • x ∈ U i ↔ x ∈ U i)
    (hscale : ∀ i (t : ℝ), t ≠ 0 → ∀ x ∈ U i, ρ i (t • x) = t^(p i) • ρ i x)
    (O : Set ((Fin k → ℝ) →L[ℝ] X)) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ T ∈ O,
      (∀ i w, w ≠ 0 → T w ∈ U i → ρ i (T w) = 0 →
        Function.Surjective ((fderiv ℝ (ρ i) (T w)).comp T)) ∧
      ∀ (l : StrongDual ℝ X) i, let m := k-(finrank ℝ (F i)+1)
        ∃ (S : Set (normalizedPlaneZero T l (U i) (ρ i))) (A : S → Set (Fin m → ℝ))
          (g : S → (Fin m → ℝ) → X), S.Countable ∧
          (∀ j, IsOpen (A j) ∧ ContDiffOn ℝ ∞ (g j) (A j) ∧ m+finrank ℝ (F i)+1=k) ∧
          (⋃ j, g j '' A j) = T '' normalizedPlaneZero T l (U i) (ρ i) := by
  obtain ⟨T,hT,ht⟩ := exists_linearFrame_transverse_conic_charts F U hU ρ hρ hsub p hcone hscale O hO hne
  refine ⟨T,hT,ht,?_⟩
  intro l i
  apply normalizedPlaneZero_countable_images T l (U i) (ρ i) (hU i) (hρ i) _ (ht i)
  intro x hx hz t hne
  rw [hscale i t hne x hx,hz,smul_zero]

end CriticalEmbedding.SignedPencils.P03
