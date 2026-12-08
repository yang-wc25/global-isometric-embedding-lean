import CriticalEmbedding.SignedPencils.P03.SignedGroupStepFromPoint

/-! # An open dense weak-rank locus in the signed sheet itself

On every nonempty open subpatch, minimize the earlier radical dimension.
The fixed rectangular Schur pivot makes its minimum locally constant.
The projective tangent bound then rules out a minimum of two or more.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set Filter Topology SignedPencilScratch
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open scoped ContDiff TensorProduct InnerProductSpace

private theorem eventually_ker_finrank_le_at_operator
    {V T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] (B : V →L[ℝ] T) :
    ∀ᶠ A : V →L[ℝ] T in 𝓝 B, finrank ℝ A.ker ≤ finrank ℝ B.ker := by
  have hpiv : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hnear : ∀ᶠ A in 𝓝 B, (rankQBlockA B A).IsInvertible :=
    (rankQBlockA_contDiff B).continuous.continuousAt.eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hpiv)
  filter_upwards [hnear] with A hA
  rw [← (rankQSchurKernelEquiv B A hA).finrank_eq]
  exact Submodule.finrank_le _

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private theorem earlierRight_eventually_le
    {P : Type*} [TopologicalSpace P]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (S : Submodule ℝ (Module.Dual ℝ E)) (φ : P → X) (x : P) (hφ : ContinuousAt φ x) :
    ∀ᶠ y in 𝓝 x, finrank ℝ (earlierRight W C S (φ y)) ≤
      finrank ℝ (earlierRight W C S (φ x)) := by
  let A := earlierCoordinatePencil W C S
  have hcont : ContinuousAt (fun y => A (φ y)) x := A.continuous.continuousAt.comp hφ
  have h := hcont.eventually (eventually_ker_finrank_le_at_operator (A (φ x)))
  filter_upwards [h] with y hy
  have left : finrank ℝ (A (φ y)).ker = finrank ℝ (earlierRight W C S (φ y)) := by
    rw [show (A (φ y)).ker = earlierRight W C S (φ y) from
      earlierCoordinatePencil_ker W C S (φ y)]
  have right : finrank ℝ (A (φ x)).ker = finrank ℝ (earlierRight W C S (φ x)) := by
    rw [show (A (φ x)).ker = earlierRight W C S (φ x) from
      earlierCoordinatePencil_ker W C S (φ x)]
  exact left ▸ right ▸ hy

private theorem injective_derivative_of_sheet_readout
    {d : ℕ} (φ : (Fin d → ℝ) → X) (read : X →L[ℝ] (Fin d → ℝ)) (offset : Fin d → ℝ)
    (x : Fin d → ℝ) (hφ : DifferentiableAt ℝ φ x)
    (hr : ∀ᶠ y in 𝓝 x, read (φ y) + offset = y) : Function.Injective (fderiv ℝ φ x) := by
  have h : HasFDerivAt (fun y => read (φ y) + offset) (read.comp (fderiv ℝ φ x)) x :=
    (read.hasFDerivAt.comp x hφ.hasFDerivAt).add_const offset
  have hid : HasFDerivAt id (read.comp (fderiv ℝ φ x)) x :=
    h.congr_of_eventuallyEq (hr.mono fun _ hy => hy.symm)
  have hi := hid.unique (hasFDerivAt_id x)
  intro a b hab
  calc
    a = (read.comp (fderiv ℝ φ x)) a := (DFunLike.congr_fun hi a).symm
    _ = (read.comp (fderiv ℝ φ x)) b := congrArg read hab
    _ = b := DFunLike.congr_fun hi b

/-- The good weak-radical set is open and intersects every nonempty
open subpatch of the given sheet. The readout proves immersion and the
constant affine functional supplies projective normalization. -/
theorem weak_rank_open_dense_on_sheet
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
    (hW : finrank ℝ W = 2*finrank ℝ X-1)
    (hsymm : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (S : Submodule ℝ (Module.Dual ℝ E)) {d : ℕ}
    (φ : (Fin d → ℝ) → X) (read : X →L[ℝ] (Fin d → ℝ)) (offset : Fin d → ℝ)
    (U : Set (Fin d → ℝ)) (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hread : ∀ y ∈ U, read (φ y) + offset = y)
    (ell : Module.Dual ℝ X) (hnorm : ∀ y ∈ U, ell (φ y) = 1)
    (J : ℕ) (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] →
      finrank ℝ (doubleStressKernel W v w) ≤ J) (hcost : finrank ℝ S + J < d) :
    let good := {y | y ∈ U ∧ finrank ℝ (earlierRight W C S (φ y)) ≤ 1}
    IsOpen good ∧ U ⊆ closure good ∧
      ∀ V : Set (Fin d → ℝ), V ⊆ U → IsOpen V → V.Nonempty → (V ∩ good).Nonempty := by
  classical
  let k := fun y => finrank ℝ (earlierRight W C S (φ y))
  let good := {y | y ∈ U ∧ k y ≤ 1}
  change IsOpen good ∧ U ⊆ closure good ∧ _
  have hsmooth (x) (hx : x ∈ U) : ContDiffAt ℝ ∞ φ x :=
    (hφ x hx).contDiffAt (hU.mem_nhds hx)
  have upper (x) (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, k y ≤ k x :=
    earlierRight_eventually_le W C S φ x (hsmooth x hx).continuousAt
  have hopen : IsOpen good := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [hU.mem_nhds hx.1,upper x hx.1] with y hy hle
    exact ⟨hy,hle.trans hx.2⟩
  have hit (V : Set (Fin d → ℝ)) (hVU : V ⊆ U) (hV : IsOpen V) (hv : V.Nonempty) :
      (V ∩ good).Nonempty := by
    let p := fun n : ℕ => ∃ y ∈ V, k y = n
    have hp : ∃ n, p n := by
      obtain ⟨y,hy⟩ := hv
      exact ⟨k y,y,hy,rfl⟩
    obtain ⟨x,hx,hkx⟩ := Nat.find_spec hp
    have hmin (y) (hy : y ∈ V) : k x ≤ k y := by
      rw [hkx]
      exact Nat.find_min' hp ⟨y,hy,rfl⟩
    have hconst : ∀ᶠ y in 𝓝 x, k y = k x := by
      filter_upwards [hV.mem_nhds hx,upper x (hVU hx)] with y hy hle
      exact le_antisymm hle (hmin y hy)
    have inU : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds (hVU hx)
    have himm := injective_derivative_of_sheet_readout φ read offset x
      ((hsmooth x (hVU hx)).differentiableAt (by simp))
      (inU.mono fun y hy => hread y hy)
    have hsmall : k x ≤ 1 := by
      by_contra! hb
      have hell : ell (φ x) ≠ 0 := (hnorm x (hVU hx)).trans_ne one_ne_zero
      have hn : ∀ᶠ y in 𝓝 x, ell (φ y) = ell (φ x) :=
        inU.mono fun y hy => (hnorm y hy).trans (hnorm x (hVU hx)).symm
      have hdim := earlier_radical_constant_rank_projective_bound W C hC hW hsymm S φ x
        (hsmooth x (hVU hx)) himm hconst hb ell hell hn J hdouble
      have : d ≤ finrank ℝ S + J := by simpa using hdim
      omega
    exact ⟨x,hx,hVU hx,hsmall⟩
  refine ⟨hopen,?_,hit⟩
  intro x hx
  apply _root_.mem_closure_iff.mpr
  intro V hV hxV
  obtain ⟨y,hy,hg⟩ := hit (V ∩ U) inter_subset_right (hV.inter hU) ⟨x,hxV,hx⟩
  exact ⟨y,hy.1,hg⟩

variable {I : Type*}

/-- A fixed projective sheet for all group elections. Its right dimension,
sign and complex discrete rank refer to the original held pencil. -/
structure SignedGroupProjectiveSheet
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (β : I → X) (mask : I → ℝ) (r : ℕ) where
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
  complexCubic : ∀ y ∈ U, ∃ L : Basis (Fin r) ℝ (leftAt W C (φ y)),
    ∃ z : Fin 2 → ℂ ⊗[ℝ] rightAt W C (φ y), span ℂ (range
      (complexMaskedCubicColumn (rightAt W C (φ y))
        (fun a => kernelForm W C (L a : C.ker)) β mask z)) = ⊤

/-- Restrict the one projective sheet to its nonempty open locus of weak
rank at least two. The remaining chart has an empty family of bad images. -/
theorem SignedGroupProjectiveSheet.electionChart
    {W : Submodule ℝ (LinearMap.BilinForm ℝ X)} {C : W →ₗ[ℝ] E} {τ : C.ker}
    {s : ℝ} {sheet : Set X} {β : I → X} {mask : I → ℝ} {r : ℕ}
    (D : SignedGroupProjectiveSheet W C τ s sheet β mask r)
    (hC : Function.Surjective C) (hW : finrank ℝ W = 2*finrank ℝ X-1)
    (hsymm : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    {J R : ℕ} (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] →
      finrank ℝ (doubleStressKernel W v w) ≤ J)
    (H : Submodule ℝ C.ker) (S : Submodule ℝ (Module.Dual ℝ E))
    (hleft : finrank ℝ H + finrank ℝ X < D.d + R) (hweak : finrank ℝ S + J < D.d) :
    Nonempty (SignedGroupElectionChart W C τ s sheet β mask r R H S Empty) := by
  let V := {y | y ∈ D.U ∧ finrank ℝ (earlierRight W C S (D.φ y)) ≤ 1}
  obtain ⟨hV,_,hhit⟩ := weak_rank_open_dense_on_sheet W C hC hW hsymm S D.φ D.read D.offset
    D.U D.openU D.smooth D.read_eq D.ell D.normalized J hdouble hweak
  obtain ⟨y,_,hy⟩ := hhit D.U Subset.rfl D.openU D.nonemptyU
  refine ⟨{
    d := D.d
    φ := D.φ
    read := D.read
    offset := D.offset
    U := V
    openU := hV
    nonemptyU := ⟨y,hy⟩
    read_eq := fun x hx => D.read_eq x hx.1
    onSheet := fun x hx => D.onSheet x hx.1
    signed := fun x hx => D.signed x hx.1
    rightDimension := fun x hx => D.rightDimension x hx.1
    leftCost := hleft
    m := Empty.elim
    Z := fun i => i.elim
    bad := fun i => i.elim
    differentiable_bad := fun i => i.elim
    dim_bad := fun i => i.elim
    coverWeak := ?_
    complexCubic := fun x hx => D.complexCubic x hx.1 }⟩
  intro x hx hbad
  have hgood := hx.2
  omega

/-- The projective chart, two stress rank bounds and the scalar dimension
comparisons give all steps with no prior weak stratification. -/
theorem signedGroupStep_of_projective_sheet
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (β : I → X) (mask : I → ℝ) (r R G J : ℕ)
    (D : SignedGroupProjectiveSheet W C τ s sheet β mask r)
    (hW : finrank ℝ W = 2*finrank ℝ X-1)
    (hsymm : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (hr : 3 ≤ r) (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J)
    (hleft : r*G + finrank ℝ X < D.d + R) (hweak : 2*G + J < D.d) :
    SignedGroupStep W C hC τ s sheet β mask r G := by
  apply signedGroupStep_of_sheet_charts (ι := Empty) W C hC τ s sheet β mask r R G hr hrank
  intro g hg H S hH hS
  have hH' : finrank ℝ H ≤ r*G := hH.trans (Nat.mul_le_mul_left r hg.le)
  have hS' : finrank ℝ S ≤ 2*G := hS.trans (Nat.mul_le_mul_left 2 hg.le)
  exact D.electionChart hC hW hsymm hdouble H S (by omega) (by omega)

/-- A fixed projective sheet for the two measured stress bounds elects all
groups and provides the original physical normalization on those groups. -/
theorem exists_normalized_signed_groups_on_projective_sheet
    {E₁ N : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [Fintype I]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E₁) (hC : Function.Surjective C)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (β : I → X) (mask : I → ℝ) (r R G J : ℕ)
    (D : SignedGroupProjectiveSheet W C τ s sheet β mask r)
    (hW : finrank ℝ W = 2*finrank ℝ X-1)
    (hsymm : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (hr : 3 ≤ r) (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J)
    (hleft : r*G + finrank ℝ X < D.d + R) (hweak : 2*G + J < D.d)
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
    (signedGroupStep_of_projective_sheet W C hC τ s sheet β mask r R G J D hW hsymm hr hrank
      hdouble hleft hweak) B P he

universe u v w

/-- The absolute choice of dimension precedes the material space and all
geometric data. The dimension comparisons for both exclusions are then
consequences of the paper's fixed group count and weak rank allowance. -/
theorem eventually_signedGroupStep_on_projective_sheet (c : ℝ) (hc : 0 ≤ c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ J : ℕ, (J : ℝ) ≤ c * Real.sqrt (n : ℝ) →
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
        (E : Type v) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (I : Type w)
        (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
        (τ : C.ker) (s : ℝ) (sheet : Set X) (β : I → X) (mask : I → ℝ)
        (D : SignedGroupProjectiveSheet W C τ s sheet β mask 96),
        finrank ℝ X = n → D.d = n/9-1-96^2 → finrank ℝ W = 2*finrank ℝ X-1 →
        (∀ q : W, ∀ a b : X, (q : LinearMap.BilinForm ℝ X) a b = (q : LinearMap.BilinForm ℝ X) b a) →
        (∀ q : C.ker, q ≠ 0 → (97*n)/100 ≤ finrank ℝ (kernelForm W C q).range) →
        (∀ a b : X, LinearIndependent ℝ ![a,b] → finrank ℝ (doubleStressKernel W a b) ≤ J) →
        SignedGroupStep W C hC τ s sheet β mask 96 (n/(17*96)) := by
  obtain ⟨N,hN⟩ := absoluteSignedGroupDimension_affine c hc
  refine ⟨N,?_⟩
  intro n hn J hJ X _ _ _ E _ _ _ I W C hC τ s sheet β mask D hnX hd hW hsymm hrank hdouble
  obtain ⟨_,_,hleft,hbudget⟩ := hN n hn
  have hl := (hleft (96*(n/(17*96))) le_rfl).2
  obtain ⟨_,_,_,_,hw,_⟩ := hbudget J hJ
  apply signedGroupStep_of_projective_sheet W C hC τ s sheet β mask 96 ((97*n)/100)
    (n/(17*96)) J D hW hsymm (by norm_num) hrank hdouble
  · rwa [hnX,hd]
  · rw [hd]
    exact hw

end CriticalEmbedding.SignedPencils.P03
