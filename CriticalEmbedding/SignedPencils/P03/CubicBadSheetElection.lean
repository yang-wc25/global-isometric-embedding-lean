import CriticalEmbedding.SignedPencils.P03.WeakRankOpenElection
import CriticalEmbedding.SignedPencils.P03.IntrinsicCubicRank

/-! # Simultaneous group election outside the intrinsic cubic failure set

The original signed sheet only prescribes its geometric data. Its cubic
failures may occupy part of the sheet. After restricting to the open weak
locus, a single election avoids the earlier left stresses and all images
covering those cubic failures.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set SignedPencilScratch
open scoped ContDiff InnerProductSpace

variable {X E I ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- On a square held pencil the right and left kernel dimensions agree
at every direction. In particular an exact-corank chart supplies the
left basis dimension without a separate geometric assumption. -/
theorem leftAt_finrank_eq_rightAt_of_square
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hsquare : finrank ℝ C.ker = finrank ℝ X) (u : X) :
    finrank ℝ (leftAt W C u) = finrank ℝ (rightAt W C u) := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  let F := (kernelForm W C).flip u
  have hr : finrank ℝ F.flip.range = finrank ℝ F.range := by
    change finrank ℝ (F.dualMap.comp (Module.evalEquiv ℝ X).toLinearMap).range = _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      LinearMap.finrank_range_dualMap_eq_finrank_range]
  have hF := F.finrank_range_add_finrank_ker
  have hflip := F.flip.finrank_range_add_finrank_ker
  change finrank ℝ F.ker = finrank ℝ F.flip.ker
  omega

/-- The projective chart of the actual signed exact-corank sheet. -/
structure ExactSignedProjectiveSheet
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (r : ℕ) where
  d : ℕ
  φ : (Fin d → ℝ) → X
  read : X →L[ℝ] (Fin d → ℝ)
  offset : Fin d → ℝ
  ell : Module.Dual ℝ X
  U : Set (Fin d → ℝ)
  openU : IsOpen U
  nonemptyU : U.Nonempty
  smooth : ContDiffOn ℝ ∞ φ U
  read_eq : ∀ y ∈ U, read (φ y) + offset = y
  normalized : ∀ y ∈ U, ell (φ y) = 1
  onSheet : ∀ y ∈ U, φ y ∈ sheet
  signed : ∀ y ∈ U, 0 < s * kernelForm W C τ (φ y) (φ y)
  rightDimension : ∀ y ∈ U, finrank ℝ (rightAt W C (φ y)) = r

/-- A single family covers the basis-independent all-pairs failures on the
sheet for the specified labels and mask. This family is fixed before any
of the earlier group spans. -/
structure IntrinsicCubicBadCharts
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (β : I → X) (mask : I → ℝ) {d : ℕ} (φ : (Fin d → ℝ) → X)
    (U : Set (Fin d → ℝ)) (ι : Type*) where
  m : ι → ℕ
  Z : ∀ i, Set (Fin (m i) → ℝ)
  bad : ∀ i, (Fin (m i) → ℝ) → X
  differentiable : ∀ i, DifferentiableOn ℝ (bad i) (Z i)
  dim_lt : ∀ i, m i < d
  covers : ∀ y ∈ U, allPairsCubicFailure W C (φ y) β mask → ∃ i, φ y ∈ bad i '' Z i

def IntrinsicCubicBadCharts.goodPart
    {W : Submodule ℝ (LinearMap.BilinForm ℝ X)} {C : W →ₗ[ℝ] E}
    {β : I → X} {mask : I → ℝ} {d : ℕ} {φ : (Fin d → ℝ) → X} {U : Set (Fin d → ℝ)}
    (B : IntrinsicCubicBadCharts W C β mask φ U ι) (sheet : Set X) : Set X :=
  {u | u ∈ sheet ∧ ¬ allPairsCubicFailure W C u β mask ∧ ∀ i, u ∉ B.bad i '' B.Z i}

/-- Use the rank of each original algebraic form in the continuous
left-incidence theorem, with the sheet restricted to an arbitrary open
subpatch and the prescribed family of bad images. -/
theorem held_left_disjoint_and_image_avoidance [Countable ι]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (H : Submodule ℝ C.ker) {R d : ℕ}
    (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    (hcost : finrank ℝ H + finrank ℝ X < d+R) (φ : (Fin d → ℝ) → X)
    (read : X →L[ℝ] (Fin d → ℝ)) (offset : Fin d → ℝ)
    (V : Set (Fin d → ℝ)) (hV : IsOpen V) (hne : V.Nonempty)
    (hread : ∀ y ∈ V, read (φ y) + offset = y)
    (m : ι → ℕ) (Z : ∀ i, Set (Fin (m i) → ℝ)) (bad : ∀ i, (Fin (m i) → ℝ) → X)
    (hd : ∀ i, DifferentiableOn ℝ (bad i) (Z i)) (hsmall : ∀ i, m i < d) :
    ∃ y ∈ V, Disjoint H (leftAt W C (φ y)) ∧ ∀ i, φ y ∉ bad i '' Z i := by
  classical
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  letI : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ
  let A := Fin (finrank ℝ C.ker) → ℝ
  let e : C.ker ≃ₗ[ℝ] A := (finBasis ℝ C.ker).equivFun
  letI : NormedAddCommGroup C.ker := NormedAddCommGroup.induced C.ker A e e.injective
  letI : NormedSpace ℝ C.ker := NormedSpace.induced ℝ C.ker A e
  let F : C.ker →ₗ[ℝ] (X →L[ℝ] StrongDual ℝ X) := continuousFormRows.comp (kernelForm W C)
  let Q : C.ker →L[ℝ] X →L[ℝ] StrongDual ℝ X :=
    { toLinearMap := F
      cont := by
        with_unfolding_all
          exact LinearMap.continuous_of_finiteDimensional
            (𝕜 := ℝ) (E := C.ker) (F' := X →L[ℝ] StrongDual ℝ X) F }
  have hR (q : H) (hq : q ≠ 0) : R ≤ finrank ℝ (Q (q : C.ker)).range := by
    change R ≤ finrank ℝ (continuousFormRows (kernelForm W C (q : C.ker))).range
    rw [continuousFormRows_rank]
    exact hrank q (fun hz => hq (Subtype.ext hz))
  obtain ⟨y,hy,hleft,havoid⟩ :=
    sheet_elects_new_left_and_avoids_images Q H hR hcost φ read offset V hV hne hread m Z bad hd hsmall
  refine ⟨y,hy,Submodule.disjoint_def.mpr ?_,havoid⟩
  intro q hq hker
  have hzero : Q q (φ y) = 0 := by
    apply ContinuousLinearMap.ext
    intro b
    exact DFunLike.congr_fun (show kernelForm W C q (φ y) = 0 from hker) b
  exact congrArg Subtype.val (hleft ⟨q,hq⟩ hzero)

/-- A single point on the weak-good open simultaneously avoids the cubic
bad charts and the earlier left radicals. At that point one real pair
retains the two new weak readings and the full actual cubic columns. -/
theorem exists_signed_group_avoiding_cubic_charts [Countable ι]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (β : I → X) (mask : I → ℝ) (r R J : ℕ)
    (D : ExactSignedProjectiveSheet W C τ s sheet r)
    (B : IntrinsicCubicBadCharts W C β mask D.φ D.U ι)
    (hW : finrank ℝ W = 2*finrank ℝ X-1) (hsquare : finrank ℝ C.ker = finrank ℝ X)
    (hsymm : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (hr : 3 ≤ r) (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J)
    (H : Submodule ℝ C.ker) (S : Submodule ℝ (Module.Dual ℝ E))
    (hleft : finrank ℝ H + finrank ℝ X < D.d+R) (hweak : finrank ℝ S + J < D.d) :
    ∃ v : SignedGroupMark W C τ s sheet β mask r,
      Disjoint H (leftAt W C v.u) ∧ LinearIndependent ℝ (fun ν => S.mkQ (v.reading hC ν)) ∧
      ¬ allPairsCubicFailure W C v.u β mask ∧ ∀ i, v.u ∉ B.bad i '' B.Z i := by
  classical
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  let V := {y | y ∈ D.U ∧ finrank ℝ (earlierRight W C S (D.φ y)) ≤ 1}
  obtain ⟨hV,_,hhit⟩ := weak_rank_open_dense_on_sheet W C hC hW hsymm S D.φ D.read D.offset
    D.U D.openU D.smooth D.read_eq D.ell D.normalized J hdouble hweak
  obtain ⟨a,_,ha⟩ := hhit D.U Subset.rfl D.openU D.nonemptyU
  obtain ⟨y,hy,hdis,havoid⟩ := held_left_disjoint_and_image_avoidance W C H hrank hleft
    D.φ D.read D.offset V hV ⟨a,ha⟩ (fun x hx => D.read_eq x hx.1)
    B.m B.Z B.bad B.differentiable B.dim_lt
  let u := D.φ y
  have hgood : ¬ allPairsCubicFailure W C u β mask := by
    intro h
    obtain ⟨i,hi⟩ := B.covers y hy.1 h
    exact havoid i hi
  have hright : finrank ℝ (rightAt W C u) = r := D.rightDimension y hy.1
  have hsmall : finrank ℝ (earlierRight W C S u) ≤ 1 := hy.2
  have hquot : 2 ≤ finrank ℝ (S.mkQ.comp (weakReading W C hC u)).range := by
    have h := quotientWeakReading_finrank W C hC S u
    omega
  letI : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ
  letI : AddCommGroup (leftAt W C u) := Module.addCommMonoidToAddCommGroup ℝ
  let L := finBasisOfFinrankEq ℝ (leftAt W C u)
    ((leftAt_finrank_eq_rightAt_of_square W C hsquare u).trans hright)
  obtain ⟨b,hb,hfull⟩ :=
    exists_real_cubic_pair_of_not_allPairsCubicFailure W C u hC β mask L S hquot hgood
  exact ⟨⟨u,D.onSheet y hy.1,D.signed y hy.1,L,b,hfull⟩,hdis,hb,hgood,havoid⟩

/-- The same cubic failure charts and projective sheet may be used for
every group, independently of the spans produced on previous steps. -/
theorem signedGroupStep_of_cubic_bad_charts [Countable ι]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (β : I → X) (mask : I → ℝ) (r R G J : ℕ)
    (D : ExactSignedProjectiveSheet W C τ s sheet r)
    (B : IntrinsicCubicBadCharts W C β mask D.φ D.U ι)
    (hW : finrank ℝ W = 2*finrank ℝ X-1) (hsquare : finrank ℝ C.ker = finrank ℝ X)
    (hsymm : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (hr : 3 ≤ r) (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J)
    (hleft : r*G + finrank ℝ X < D.d+R) (hweak : 2*G + J < D.d) :
    SignedGroupStep W C hC τ s sheet β mask r G := by
  intro g hg H S hH hS
  have hl := hH.trans (Nat.mul_le_mul_left r hg.le)
  have hw := hS.trans (Nat.mul_le_mul_left 2 hg.le)
  obtain ⟨v,hdis,hi,_⟩ := exists_signed_group_avoiding_cubic_charts W C hC τ s sheet β mask
    r R J D B hW hsquare hsymm hr hrank hdouble H S (by omega) (by omega)
  exact ⟨v,hdis,hi⟩

/-- Keep membership in the original signed sheet and avoidance of every
cubic bad image in the marks themselves through all later frame changes. -/
theorem signedGroupStep_outside_cubic_bad_charts [Countable ι]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (β : I → X) (mask : I → ℝ) (r R G J : ℕ)
    (D : ExactSignedProjectiveSheet W C τ s sheet r)
    (B : IntrinsicCubicBadCharts W C β mask D.φ D.U ι)
    (hW : finrank ℝ W = 2*finrank ℝ X-1) (hsquare : finrank ℝ C.ker = finrank ℝ X)
    (hsymm : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (hr : 3 ≤ r) (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J)
    (hleft : r*G + finrank ℝ X < D.d+R) (hweak : 2*G + J < D.d) :
    SignedGroupStep W C hC τ s (B.goodPart sheet) β mask r G := by
  intro g hg H S hH hS
  have hl := hH.trans (Nat.mul_le_mul_left r hg.le)
  have hw := hS.trans (Nat.mul_le_mul_left 2 hg.le)
  obtain ⟨v,hdis,hi,hgood,havoid⟩ := exists_signed_group_avoiding_cubic_charts W C hC τ s
    sheet β mask r R J D B hW hsquare hsymm hr hrank hdouble H S (by omega) (by omega)
  exact ⟨⟨v.u,⟨v.onSheet,hgood,havoid⟩,v.signed,v.leftBasis,v.rightPair,v.cubic⟩,hdis,hi⟩

/-- All elected groups avoid the intrinsic cubic failure images. The joint
left and weak ranks, the groupwise cubic spans, and the physical normalized
right vectors are obtained for the very same points. -/
theorem exists_normalized_groups_outside_cubic_bad_charts
    {E₁ N : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [Fintype I] [Countable ι]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E₁) (hC : Function.Surjective C)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (β : I → X) (mask : I → ℝ) (r R G J : ℕ)
    (D : ExactSignedProjectiveSheet W C τ s sheet r)
    (B : IntrinsicCubicBadCharts W C β mask D.φ D.U ι)
    (hW : finrank ℝ W = 2*finrank ℝ X-1) (hsquare : finrank ℝ C.ker = finrank ℝ X)
    (hsymm : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (hr : 3 ≤ r) (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J)
    (hleft : r*G + finrank ℝ X < D.d+R) (hweak : 2*G + J < D.d)
    (B₀ : W →ₗ[ℝ] N) (P : (u : X) → rightAt W C u →ₗ[ℝ] N)
    (he : ∀ u ∈ sheet, ∀ (b : rightAt W C u) (q : W),
      ⟪P u b,B₀ q⟫_ℝ = (q : LinearMap.BilinForm ℝ X) u b) :
    ∃ v : Fin G → SignedGroupMark W C τ s (B.goodPart sheet) β mask r,
      LinearIndependent ℝ (fun i : Fin G × Fin r => (v i.1).leftVector i.2) ∧
      ∃ A : Fin G → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
        let b := fun g => reframe (v g).rightPair (A g)
        (∀ g, Orthonormal ℝ (P (v g).u ∘ b g)) ∧
        LinearIndependent ℝ (fun i : Fin G × Fin 2 => weakReading W C hC (v i.1).u (b i.1 i.2)) ∧
        ∀ g, span ℝ (Set.range (fun j => mask j • markedCubicColumn
          (fun a => kernelForm W C ((v g).leftVector a)) (fun ν => (b g ν : X)) (β j))) = ⊤ :=
  exists_normalized_independent_signed_groups W C hC τ s (B.goodPart sheet) β mask r G
    (signedGroupStep_outside_cubic_bad_charts W C hC τ s sheet β mask r R G J D B hW hsquare
      hsymm hr hrank hdouble hleft hweak) B₀ P (fun u hu b q => he u hu.1 b q)

universe u v w z

/-- On the absolute tail, the paper's fixed rank and group counts pay for
the two scalar costs. The dimension threshold precedes all sheet and
incidence data. -/
theorem eventually_signedGroupStep_outside_cubic_bad_charts (c : ℝ) (hc : 0 ≤ c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ J : ℕ, (J : ℝ) ≤ c * Real.sqrt (n : ℝ) →
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
        (E : Type v) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
        (I : Type w) (ι : Type z) [Countable ι]
        (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
        (τ : C.ker) (s : ℝ) (sheet : Set X) (β : I → X) (mask : I → ℝ)
        (D : ExactSignedProjectiveSheet W C τ s sheet 96) (B : IntrinsicCubicBadCharts W C β mask D.φ D.U ι),
        finrank ℝ X = n → D.d = n/9-1-96^2 → finrank ℝ W = 2*n-1 → finrank ℝ E = n-1 →
        (∀ q : W, ∀ a b : X, (q : LinearMap.BilinForm ℝ X) a b = (q : LinearMap.BilinForm ℝ X) b a) →
        (∀ q : C.ker, q ≠ 0 → (97*n)/100 ≤ finrank ℝ (kernelForm W C q).range) →
        (∀ a b : X, LinearIndependent ℝ ![a,b] → finrank ℝ (doubleStressKernel W a b) ≤ J) →
        SignedGroupStep W C hC τ s (B.goodPart sheet) β mask 96 (n/(17*96)) := by
  obtain ⟨N,hN⟩ := absoluteSignedGroupDimension_affine c hc
  refine ⟨N,?_⟩
  intro n hn J hJ X _ _ _ E _ _ _ I ι _ W C hC τ s sheet β mask D B hnX hd hW hE hsymm hrank hdouble
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  obtain ⟨hrn,_,hleft,hbudget⟩ := hN n hn
  have hl := (hleft (96*(n/(17*96))) le_rfl).2
  obtain ⟨_,_,_,_,hw,_⟩ := hbudget J hJ
  have hnull := C.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hC,finrank_top] at hnull
  apply signedGroupStep_outside_cubic_bad_charts W C hC τ s sheet β mask 96 ((97*n)/100)
    (n/(17*96)) J D B (by rwa [hnX]) (by omega) hsymm (by norm_num) hrank hdouble
  · rwa [hnX,hd]
  · rw [hd]
    exact hw

end CriticalEmbedding.SignedPencils.P03

