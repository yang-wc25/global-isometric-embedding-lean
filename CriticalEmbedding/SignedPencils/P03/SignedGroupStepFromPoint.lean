import CriticalEmbedding.SignedPencils.P03.IndependentSignedGroups
import CriticalEmbedding.SignedPencils.P03.LeftRadicalElection
import CriticalEmbedding.SignedPencils.P03.RealCubicPairElection

/-! # Elect the next group from a signed sheet and the weak radical locus

The left incidence is applied to the original stress forms, after endowing
their finite-dimensional kernel with a basis norm. The single elected
point then supplies both the independent quotient readings and the discrete
cubic rank in its own right space.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set SignedPencilScratch
open scoped TensorProduct InnerProductSpace

variable {X E J ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def continuousFormRows :
    LinearMap.BilinForm ℝ X →ₗ[ℝ] (X →L[ℝ] StrongDual ℝ X) where
  toFun Q := ((LinearMap.toContinuousLinearMap : Module.Dual ℝ X ≃ₗ[ℝ] StrongDual ℝ X
    ).toLinearMap.comp Q).toContinuousLinearMap
  map_add' Q Q' := by ext u b; rfl
  map_smul' a Q := by ext u b; rfl

theorem continuousFormRows_rank (Q : LinearMap.BilinForm ℝ X) :
    finrank ℝ (continuousFormRows Q).range = finrank ℝ Q.range := by
  have hk : (continuousFormRows Q).ker = Q.ker := by
    ext u
    constructor
    · intro h
      apply LinearMap.ext
      intro b
      exact DFunLike.congr_fun (show continuousFormRows Q u = 0 from h) b
    · intro h
      apply ContinuousLinearMap.ext
      intro b
      exact DFunLike.congr_fun (show Q u = 0 from h) b
  have hc := (continuousFormRows Q).toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ (continuousFormRows Q).range + finrank ℝ (continuousFormRows Q).ker =
    finrank ℝ X at hc
  rw [hk] at hc
  exact Nat.add_right_cancel (hc.trans Q.finrank_range_add_finrank_ker.symm)

/-- The sheet and its finite-dimensional incidence data for the two
specific earlier spans. The complex right-pair witness is in the actual
right kernel at each sheet coordinate. -/
structure SignedGroupElectionChart
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (β : J → X) (mask : J → ℝ)
    (r R : ℕ) (H : Submodule ℝ C.ker) (S : Submodule ℝ (Module.Dual ℝ E))
    (ι : Type*) where
  d : ℕ
  φ : (Fin d → ℝ) → X
  read : X →L[ℝ] (Fin d → ℝ)
  offset : Fin d → ℝ
  U : Set (Fin d → ℝ)
  openU : IsOpen U
  nonemptyU : U.Nonempty
  read_eq : ∀ y ∈ U, read (φ y) + offset = y
  onSheet : ∀ y ∈ U, φ y ∈ sheet
  signed : ∀ y ∈ U, 0 < s * kernelForm W C τ (φ y) (φ y)
  rightDimension : ∀ y ∈ U, finrank ℝ (rightAt W C (φ y)) = r
  leftCost : finrank ℝ H + finrank ℝ X < d + R
  m : ι → ℕ
  Z : ∀ i, Set (Fin (m i) → ℝ)
  bad : ∀ i, (Fin (m i) → ℝ) → X
  differentiable_bad : ∀ i, DifferentiableOn ℝ (bad i) (Z i)
  dim_bad : ∀ i, m i < d
  coverWeak : ∀ y ∈ U, 2 ≤ finrank ℝ (earlierRight W C S (φ y)) → ∃ i, φ y ∈ bad i '' Z i
  complexCubic : ∀ y ∈ U, ∃ L : Basis (Fin r) ℝ (leftAt W C (φ y)),
    ∃ z : Fin 2 → ℂ ⊗[ℝ] rightAt W C (φ y), span ℂ (range
      (complexMaskedCubicColumn (rightAt W C (φ y))
        (fun a => kernelForm W C (L a : C.ker)) β mask z)) = ⊤

/-- Excluding the earlier left radicals and the weak incidence images
selects one sheet coordinate. At that coordinate a real cubic pair with two
new quotient readings is obtained from the complex discrete minor. -/
theorem exists_signed_group_on_election_chart [Countable ι]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (β : J → X) (mask : J → ℝ) (r R : ℕ)
    (hr : 3 ≤ r) (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    (H : Submodule ℝ C.ker) (S : Submodule ℝ (Module.Dual ℝ E))
    (D : SignedGroupElectionChart W C τ s sheet β mask r R H S ι) :
    ∃ v : SignedGroupMark W C τ s sheet β mask r,
      Disjoint H (leftAt W C v.u) ∧ LinearIndependent ℝ (fun i => S.mkQ (v.reading hC i)) := by
  classical
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  letI : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ
  let F := Fin (finrank ℝ C.ker) → ℝ
  let e : C.ker ≃ₗ[ℝ] F := (finBasis ℝ C.ker).equivFun
  letI : NormedAddCommGroup C.ker := NormedAddCommGroup.induced C.ker F e e.injective
  letI : NormedSpace ℝ C.ker := NormedSpace.induced ℝ C.ker F e
  let q : C.ker →ₗ[ℝ] (X →L[ℝ] StrongDual ℝ X) :=
    continuousFormRows.comp (kernelForm W C)
  let Q : C.ker →L[ℝ] X →L[ℝ] StrongDual ℝ X :=
    { toLinearMap := q
      cont := by
        with_unfolding_all
          exact LinearMap.continuous_of_finiteDimensional
            (𝕜 := ℝ) (E := C.ker) (F' := X →L[ℝ] StrongDual ℝ X) q }
  have hR (q : H) (hq : q ≠ 0) : R ≤ finrank ℝ (Q (q : C.ker)).range := by
    change R ≤ finrank ℝ (continuousFormRows (kernelForm W C (q : C.ker))).range
    rw [continuousFormRows_rank]
    exact hrank q (fun h => hq (Subtype.ext h))
  obtain ⟨y,hy,hleft,havoid⟩ := sheet_elects_new_left_and_avoids_images Q H hR D.leftCost
    D.φ D.read D.offset D.U D.openU D.nonemptyU D.read_eq D.m D.Z D.bad D.differentiable_bad D.dim_bad
  let u := D.φ y
  have hdis : Disjoint H (leftAt W C u) := by
    apply Submodule.disjoint_def.mpr
    intro q hq hker
    have hzero : Q q u = 0 := by
      apply ContinuousLinearMap.ext
      intro b
      exact DFunLike.congr_fun (show kernelForm W C q u = 0 from hker) b
    exact congrArg Subtype.val (hleft ⟨q,hq⟩ hzero)
  have hsmall : finrank ℝ (earlierRight W C S u) ≤ 1 := by
    by_contra! h
    obtain ⟨i,hi⟩ := D.coverWeak y hy (by
      change 2 ≤ finrank ℝ (earlierRight W C S u)
      omega)
    exact havoid i hi
  have hweak : 2 ≤ finrank ℝ (S.mkQ.comp (weakReading W C hC u)).range := by
    have hdim := quotientWeakReading_finrank W C hC S u
    have hright : finrank ℝ (rightAt W C u) = r := D.rightDimension y hy
    omega
  obtain ⟨L,z,hz⟩ := D.complexCubic y hy
  obtain ⟨b,hb,hfull⟩ := exists_real_cubic_pair_with_independent_weak W C hC S u
    (fun a => kernelForm W C (L a : C.ker)) β mask hweak ⟨z,hz⟩
  exact ⟨⟨u,D.onSheet y hy,D.signed y hy,L,b,hfull⟩,hdis,hb⟩

/-- The same sheet may be restricted to different open coordinate domains
for different earlier spans. No point choice precedes either exclusion. -/
theorem signedGroupStep_of_sheet_charts [Countable ι]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (β : J → X) (mask : J → ℝ) (r R G : ℕ)
    (hr : 3 ≤ r) (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    (charts : ∀ g : ℕ, g < G → ∀ (H : Submodule ℝ C.ker) (S : Submodule ℝ (Module.Dual ℝ E)),
      finrank ℝ H ≤ r*g → finrank ℝ S ≤ 2*g →
      Nonempty (SignedGroupElectionChart W C τ s sheet β mask r R H S ι)) :
    SignedGroupStep W C hC τ s sheet β mask r G := by
  intro g hg H S hH hS
  obtain ⟨D⟩ := charts g hg H S hH hS
  exact exists_signed_group_on_election_chart W C hC τ s sheet β mask r R hr hrank H S D

/-- Run the group elections on the physical sheet and normalize their right
pairs by the actual normal lifts in the common Euclidean space. -/
theorem exists_normalized_signed_groups_on_sheet
    {E₁ N : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [Fintype J] [Countable ι]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E₁) (hC : Function.Surjective C)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (β : J → X) (mask : J → ℝ) (r R G : ℕ)
    (hr : 3 ≤ r) (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    (charts : ∀ g : ℕ, g < G → ∀ (H : Submodule ℝ C.ker) (S : Submodule ℝ (Module.Dual ℝ E₁)),
      finrank ℝ H ≤ r*g → finrank ℝ S ≤ 2*g →
      Nonempty (SignedGroupElectionChart W C τ s sheet β mask r R H S ι))
    (B : W →ₗ[ℝ] N) (P : (u : X) → rightAt W C u →ₗ[ℝ] N)
    (he : ∀ u ∈ sheet, ∀ (b : rightAt W C u) (q : W),
      ⟪P u b,B q⟫_ℝ = (q : LinearMap.BilinForm ℝ X) u b) :
    ∃ v : Fin G → SignedGroupMark W C τ s sheet β mask r,
      LinearIndependent ℝ (fun z : Fin G × Fin r => (v z.1).leftVector z.2) ∧
      ∃ A : Fin G → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
        let b := fun g => reframe (v g).rightPair (A g)
        (∀ g, Orthonormal ℝ (P (v g).u ∘ b g)) ∧
        LinearIndependent ℝ (fun z : Fin G × Fin 2 => weakReading W C hC (v z.1).u (b z.1 z.2)) ∧
        ∀ g, span ℝ (Set.range (fun j => mask j • markedCubicColumn
          (fun a => kernelForm W C ((v g).leftVector a)) (fun ν => (b g ν : X)) (β j))) = ⊤ :=
  exists_normalized_independent_signed_groups W C hC τ s sheet β mask r G
    (signedGroupStep_of_sheet_charts W C hC τ s sheet β mask r R G hr hrank charts) B P he

end CriticalEmbedding.SignedPencils.P03
