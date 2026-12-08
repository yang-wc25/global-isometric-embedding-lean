import CriticalEmbedding.SignedPencils.P04.ActualCubicShapeDerivative
import CriticalEmbedding.SignedPencils.P04.SmoothImplicitPatch

/-! # Continuation of an ordinary mark when the entire shape changes

The moving kernel of the shape is first graphed over the original stress
kernel. The pulled mixed pencil therefore has fixed source and target.
Four genuine angular pivot variables then solve its ordinary Schur block.
Both kernel graphs use the same current physical shape and angular label.
-/

noncomputable section
open Module Filter Topology Set GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Phase1
open scoped InnerProductSpace ContDiff

namespace CriticalEmbedding.SignedPencils.P04

variable {Y V H P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private theorem pivot_pair_smooth {A Y P : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (R : A →L[ℝ] P) :
    ContDiff ℝ ∞ (fun z : Y × A => (z.1,R z.2)) :=
  contDiff_fst.prodMk (ContDiff.comp (f := (Prod.snd : Y × A → A)) (g := (R : A → P))
    R.contDiff contDiff_snd)

private abbrev pivotIdentityDerivative {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : A → A) : Prop := HasFDerivAt f (ContinuousLinearMap.id ℝ A) 0

private theorem pivot_right_derivative {A P : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (g : P → A) (D : P →L[ℝ] A) (R : A →ₗ[ℝ] P)
    (deriv : HasFDerivAt g D 0) (right : ∀ a,D (R a)=a) :
    HasFDerivAt (fun a => g (R a)) (ContinuousLinearMap.id ℝ A) 0 := by
  let L : A →L[ℝ] P := R.toContinuousLinearMap
  have dg : HasFDerivAt g D (L 0) := by simpa only [map_zero] using deriv
  have h := HasFDerivAt.comp (f := fun a : A => L a) (g := g) (0:A) dg L.hasFDerivAt
  have idn : D.comp L=ContinuousLinearMap.id ℝ A := ContinuousLinearMap.ext right
  rw [idn] at h
  exact h

/-- Solve the actual normal coordinates while the rest of the data varies.
At an ordinary square pencil the solved space is the four-dimensional
space of maps from its two-dimensional kernel to its two-dimensional
cokernel. The angular right inverse is obtained from the given normal. -/
theorem exists_ordinary_angular_pivot (B : V →L[ℝ] H) (D : P →L[ℝ] (V →L[ℝ] H))
    (F : Y × P → V →L[ℝ] H) (y₀ : Y)
    (hF : ∀ᶠ z in 𝓝 (y₀,0), ContDiffAt ℝ ∞ F z)
    (hbase : ∀ p, F (y₀,p) = B + D p)
    (honto : Function.Surjective ((rankQNormalBlock B).comp D)) :
    ∃ p : Y → P, p y₀ = 0 ∧ ∀ᶠ y in 𝓝 y₀,
      let A := F (y,p y)
      ContDiffAt ℝ ∞ p y ∧ ContDiffAt ℝ ∞ (fun w => F (w,p w)) y ∧
        (rankQBlockA B A).IsInvertible ∧ rankQSchur B A = 0 ∧
        finrank ℝ A.ker = finrank ℝ B.ker := by
  let T := (rankQNormalBlock B).comp D
  obtain ⟨R,hR⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr honto)
  let V₀ := B.ker →L[ℝ] B.rangeᗮ
  let pair := fun z : Y × V₀ => (z.1,R z.2)
  let K := fun z : Y × V₀ => rankQSchur B (F (pair z))
  have hpair : ContDiff ℝ ∞ pair := pivot_pair_smooth (Y := Y) (A := V₀) R
  have hp₀ : pair (y₀,0) = (y₀,0) := by simp [pair]
  have hbase₀ : F (y₀,0) = B := by simp [hbase]
  have hi : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have ht : Tendsto pair (𝓝 ((y₀,0):Y × V₀)) (𝓝 (y₀,0)) := by
    simpa only [hp₀] using (hpair.continuous.continuousAt (x := (y₀,(0:V₀)))).tendsto
  have hmodel : Tendsto (F ∘ pair) (𝓝 ((y₀,0):Y × V₀)) (𝓝 B) := by
    simpa only [hbase₀] using hF.self_of_nhds.continuousAt.tendsto.comp ht
  have hpivot := (((rankQBlockA_contDiff B).continuous.continuousAt (x := B)).tendsto.comp hmodel).eventually
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hi)
  have hK : ∀ᶠ z in 𝓝 ((y₀,0):Y × V₀), ContDiffAt ℝ ∞ K z := by
    filter_upwards [hpivot,ht.eventually hF] with z hz hf
    exact (rankQSchur_contDiffAt B _ hz).comp z (hf.comp z hpair.contDiffAt)
  have hK₀ : K (y₀,0) = 0 := by simp [K,hp₀,hbase₀]
  have hvert : pivotIdentityDerivative (A := V₀) (fun v => K (y₀,v)) := by
    have hd : HasFDerivAt (fun p : P => rankQSchur B (B+D p)) T 0 :=
      rankQSchur_hasFDerivAt_add_packet B D
    have right (v : V₀) : T (R v)=v := DFunLike.congr_fun hR v
    have pulled := pivot_right_derivative (A := V₀) (P := P)
      (fun p : P => rankQSchur B (B+D p)) T R.toLinearMap hd right
    simpa only [pivotIdentityDerivative,K,pair,hbase] using! pulled
  have hinr : HasFDerivAt (fun v : V₀ => (y₀,v)) (ContinuousLinearMap.inr ℝ Y V₀) 0 :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) y₀ (0:V₀)
  have hiv : (fderiv ℝ K ((y₀,0):Y × V₀) ∘L ContinuousLinearMap.inr ℝ Y V₀).IsInvertible := by
    have hd := (hK.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp 0 hinr
    rw [hd.unique hvert]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  let g := hK.self_of_nhds.implicitFunction (by simp) hiv
  have hg₀ : g y₀ = 0 := hK.self_of_nhds.implicitFunction_apply_self (by simp) hiv
  have hg : ContDiffAt ℝ ∞ g y₀ := hK.self_of_nhds.contDiffAt_implicitFunction (by simp) hiv
  have hroot : ∀ᶠ y in 𝓝 y₀, K (y,g y) = 0 := by
    simpa only [hK₀] using hK.self_of_nhds.eventually_apply_implicitFunction (by simp) hiv
  have hgs : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ g y :=
    smoothNear_implicit_branch K g y₀ (by simpa only [hg₀] using hK) hg
      (by simpa only [hg₀] using hiv) hroot
  have hgraph : Tendsto (fun y => (y,g y)) (𝓝 y₀) (𝓝 ((y₀,0):Y × V₀)) := by
    simpa only [hg₀,id_eq] using! (continuousAt_id.prodMk hg.continuousAt).tendsto
  refine ⟨R ∘ g,by simp [hg₀],?_⟩
  filter_upwards [hgs,hroot,hgraph.eventually hpivot,(ht.comp hgraph).eventually hF] with y hy hzero hpi hfy
  let A := F (y,R (g y))
  have hcor := (rankQSchurKernelEquiv B A hpi).finrank_eq.symm
  change rankQSchur B A = 0 at hzero
  rw [hzero] at hcor
  have dim : finrank ℝ A.ker=finrank ℝ B.ker := by
    calc
      _ = finrank ℝ ((0 : B.ker →ₗ[ℝ] B.rangeᗮ).ker) := hcor
      _ = _ := by rw [LinearMap.ker_zero,Submodule.finrank_top]
  have graphSmooth : ContDiffAt ℝ ∞ (fun w : Y => (w,g w)) y := contDiffAt_id.prodMk hy
  have fullPair : ContDiffAt ℝ ∞ (fun w : Y => pair (w,g w)) y :=
    ContDiffAt.comp (f := fun w : Y => (w,g w)) (g := pair) y hpair.contDiffAt graphSmooth
  have selected : ContDiffAt ℝ ∞ (R ∘ g) y := fullPair.snd
  have composed : ContDiffAt ℝ ∞ (fun w : Y => F (w,R (g w))) y :=
    ContDiffAt.comp (f := fun w : Y => pair (w,g w)) (g := F) y hfy fullPair
  exact ⟨selected,composed,hpi,hzero,dim⟩

variable {S N : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]

/-- When the original shape is onto, its Schur kernel graph takes the
whole reference kernel bijectively onto the current true kernel. -/
theorem shape_kernel_graph_range (C₀ C : S →L[ℝ] N) (h₀ : Function.Surjective C₀)
    (hp : (rankQBlockA C₀ C).IsInvertible) :
    (rankQKernelGraph C₀ C).range = C.ker := by
  have hn : C₀.rangeᗮ = ⊥ := by simp [show C₀.range = ⊤ from LinearMap.range_eq_top.mpr h₀]
  apply le_antisymm
  · rintro _ ⟨k,rfl⟩
    apply (rankQKernelGraph_mem_ker_iff C₀ C hp k).mpr
    apply Subtype.ext
    let z := rankQSchur C₀ C k
    have mem : (z : N) ∈ (⊥ : Submodule ℝ N) := hn.le z.property
    change (z : N) = 0
    simpa using mem
  · intro x hx
    exact ⟨rankQKernelProjection C₀ x,rankQKernelGraph_projection_of_mem_ker C₀ C hp x hx⟩

/-- The angular mixed contraction on the whole stress fiber before a moving
kernel is inserted. -/
def ambientMixedAngularPencil (j : S ≃ₗ[ℝ] SymmetricSquare V) :
    StrongDual ℝ V →L[ℝ] (StrongDual ℝ V →L[ℝ] StrongDual ℝ S) :=
  (ContinuousLinearMap.precomp (StrongDual ℝ S) (contractionKernelCovectorOperator j.toLinearMap)).comp
    (ContinuousLinearMap.compL ℝ S V ℝ)

/-- Pull the moving stress kernel back to its reference fiber by the *actual*
shape's kernel graph, and use the Euclidean Riesz map there. -/
def shapeTrivializedPencil (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ C : S →L[ℝ] N)
    (ξ : StrongDual ℝ V) : StrongDual ℝ V →L[ℝ] C₀.ker :=
  let pull := (ContinuousLinearMap.compL ℝ C₀.ker S ℝ).flip (rankQKernelGraph C₀ C)
  (InnerProductSpace.toDual ℝ C₀.ker).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (pull.comp (ambientMixedAngularPencil j ξ))

theorem shapeTrivializedPencil_read (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ C : S →L[ℝ] N)
    (ξ β : StrongDual ℝ V) (q : C₀.ker) :
    ⟪shapeTrivializedPencil j C₀ C ξ β,q⟫_ℝ =
      mixedStressCovector j ξ β (rankQKernelGraph C₀ C q) := InnerProductSpace.toDual_symm_apply

theorem shapeTrivializedPencil_self (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N) (ξ : StrongDual ℝ V) :
    shapeTrivializedPencil j C C ξ = mixedStressRieszPencil j C ξ := by
  apply ContinuousLinearMap.ext
  intro β
  apply (InnerProductSpace.toDual ℝ C.ker).injective
  ext q
  change ⟪shapeTrivializedPencil j C C ξ β,q⟫_ℝ = ⟪mixedStressRieszPencil j C ξ β,q⟫_ℝ
  rw [shapeTrivializedPencil_read,openedKernelGraph_self]
  exact (show ⟪mixedStressRieszPencil j C ξ β,q⟫_ℝ = mixedStressCovector j ξ β (q : S) from
    InnerProductSpace.toDual_symm_apply).symm

theorem shapeTrivializedPencil_ker (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ C : S →L[ℝ] N)
    (h₀ : Function.Surjective C₀) (hp : (rankQBlockA C₀ C).IsInvertible) (ξ : StrongDual ℝ V) :
    (shapeTrivializedPencil j C₀ C ξ).ker = (mixedStressPencil j C ξ).ker := by
  ext β
  change shapeTrivializedPencil j C₀ C ξ β = 0 ↔ mixedStressPencil j C ξ β = 0
  constructor
  · intro h
    ext q
    obtain ⟨z,hz⟩ := show (q : S) ∈ (rankQKernelGraph C₀ C).range by
      rw [shape_kernel_graph_range C₀ C h₀ hp]; exact q.property
    have hr := shapeTrivializedPencil_read j C₀ C ξ β z
    change rankQKernelGraph C₀ C z = (q : S) at hz
    rw [h,inner_zero_left,hz] at hr
    simpa only [mixedStressPencil_apply,mixedStressCovector_apply,ContinuousLinearMap.zero_apply] using hr.symm
  · intro h
    apply (InnerProductSpace.toDual ℝ C₀.ker).injective
    rw [map_zero]
    ext z
    change ⟪shapeTrivializedPencil j C₀ C ξ β,z⟫_ℝ = 0
    rw [shapeTrivializedPencil_read]
    have hmem : rankQKernelGraph C₀ C z ∈ C.ker :=
      shape_kernel_graph_range C₀ C h₀ hp ▸ ⟨z,rfl⟩
    exact DFunLike.congr_fun h ⟨_,hmem⟩

section SmoothPulledPencil

private theorem smooth_linear_read {A B X : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : A →ₗ[ℝ] B) (g : X → A) (x : X) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun t => L (g t)) x :=
  L.toContinuousLinearMap.contDiff.contDiffAt.comp x hg

private theorem smooth_dual_pullback {X A B : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (g : X → A →L[ℝ] B) (x : X) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => (ContinuousLinearMap.compL ℝ A B ℝ).flip (g y)) x := by
  let L : (A →L[ℝ] B) →ₗ[ℝ] ((B →L[ℝ] ℝ) →L[ℝ] (A →L[ℝ] ℝ)) :=
    { toFun := fun t => (ContinuousLinearMap.compL ℝ A B ℝ).flip t
      map_add' := by intro r s; ext u v; exact map_add u (r v) (s v)
      map_smul' := by intro a r; ext u v; exact map_smul u a (r v) }
  exact smooth_linear_read (A := A →L[ℝ] B) (B := (B →L[ℝ] ℝ) →L[ℝ] (A →L[ℝ] ℝ))
    L g x hg

/-- Smooth dependence of the actual pulled pencil on *both* the full shape
and the angular label. -/
theorem shapeTrivializedPencil_smooth (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ C : S →L[ℝ] N)
    (hp : (rankQBlockA C₀ C).IsInvertible) (ξ : StrongDual ℝ V) :
    ContDiffAt ℝ ∞ (fun z : (S →L[ℝ] N) × StrongDual ℝ V => shapeTrivializedPencil j C₀ z.1 z.2) (C,ξ) := by
  let E := (InnerProductSpace.toDual ℝ C₀.ker).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let U := (S →L[ℝ] N) × StrongDual ℝ V
  have hG : ContDiffAt ℝ ∞ (fun z : U => rankQKernelGraph C₀ z.1) (C,ξ) :=
    ContDiffAt.comp (f := (Prod.fst : U → (S →L[ℝ] N))) (g := rankQKernelGraph C₀) (C,ξ)
      (schur_graphs_smooth_at_pivot C₀ C hp).1 contDiffAt_fst
  have hL := smooth_dual_pullback (fun z : U => rankQKernelGraph C₀ z.1) (C,ξ) hG
  have hA : ContDiffAt ℝ ∞ (fun z : U => ambientMixedAngularPencil j z.2) (C,ξ) :=
    smooth_linear_read (A := StrongDual ℝ V) (B := StrongDual ℝ V →L[ℝ] StrongDual ℝ S)
      (ambientMixedAngularPencil j).toLinearMap (Prod.snd : U → StrongDual ℝ V) (C,ξ) contDiffAt_snd
  exact (contDiffAt_const (c:=E)).clm_comp (hL.clm_comp hA)

end SmoothPulledPencil


/-- Continue the actual signed ordinary point and its nominated left and
right rows under changes of the entire shape. The stress vectors now live
in the kernel of the *new* shape; every null equation uses its own pencil. -/
theorem exists_marked_frame_for_nearby_shapes {m : ℕ} {κ : Type*} (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C₀ : S →L[ℝ] N) (hC : Function.Surjective C₀) (ξ₀ : StrongDual ℝ V)
    (D : P →L[ℝ] StrongDual ℝ V)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ ξ₀)).comp
      ((mixedStressRieszPencil j C₀).comp D)))
    (hm : finrank ℝ (mixedStressPencil j C₀ ξ₀).ker = m)
    (b : Fin 2 → (mixedStressRieszPencil j C₀ ξ₀).ker)
    (a : κ → (mixedStressRieszPencil j C₀ ξ₀).rangeᗮ) (σ : C₀.ker) (s : ℝ)
    (hsign : 0 < s * mixedStressPencil j C₀ ξ₀ ξ₀ σ) :
    ∃ p : (S →L[ℝ] N) → P, ∃ r : (S →L[ℝ] N) → Fin 2 → StrongDual ℝ V,
      ∃ Q : (S →L[ℝ] N) → κ → S,
      let ξ := fun C => ξ₀ + D (p C)
      let τ := fun C => rankQKernelGraph C₀ C σ
      p C₀ = 0 ∧ (∀ i, r C₀ i = (b i : StrongDual ℝ V)) ∧
      (∀ i, Q C₀ i = ((a i : C₀.ker) : S)) ∧
      ∀ᶠ (C : S →L[ℝ] N) in 𝓝 C₀, Function.Surjective C ∧ ContDiffAt ℝ ∞ ξ C ∧
        (∀ i, ContDiffAt ℝ ∞ (fun C => r C i) C) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun C => Q C i) C) ∧
        finrank ℝ (mixedStressPencil j C (ξ C)).ker = m ∧
        τ C ∈ C.ker ∧ 0 < s * mixedStressCovector j (ξ C) (ξ C) (τ C) ∧
        (∀ i, mixedStressPencil j C (ξ C) (r C i) = 0) ∧
        ∀ i, Q C i ∈ C.ker ∧ ∀ β, mixedStressCovector j (ξ C) β (Q C i) = 0 := by
  let B := mixedStressRieszPencil j C₀ ξ₀
  let L := (mixedStressRieszPencil j C₀).comp D
  let angle := fun v : P => ξ₀ + D v
  let F := fun z : (S →L[ℝ] N) × P => shapeTrivializedPencil j C₀ z.1 (angle z.2)
  have hi : (rankQBlockA C₀ C₀).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hshape : ∀ᶠ C in 𝓝 C₀, (rankQBlockA C₀ C).IsInvertible :=
    ((rankQBlockA_contDiff C₀).continuous.continuousAt (x := C₀)).eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hi)
  have hF : ∀ᶠ z in 𝓝 (C₀,(0:P)), ContDiffAt ℝ ∞ F z := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually hshape] with z hz
    exact (shapeTrivializedPencil_smooth j C₀ z.1 hz (angle z.2)).comp z
      (contDiffAt_fst.prodMk (contDiffAt_const.add (D.contDiff.contDiffAt.comp z contDiffAt_snd)))
  have hbase (v : P) : F (C₀,v) = B + L v := by
    rw [show F (C₀,v) = mixedStressRieszPencil j C₀ (angle v) from shapeTrivializedPencil_self _ _ _]
    exact map_add _ _ _
  obtain ⟨p,hp₀,hp⟩ := exists_ordinary_angular_pivot B L F C₀ hF hbase hn
  let ξ := fun C => angle (p C)
  let A := fun C => F (C,p C)
  let r := fun C i => rankQKernelGraph B (A C) (b i)
  let q := fun C i => schurCokernelGraph B (A C) (a i)
  let Q := fun C i => rankQKernelGraph C₀ C (q C i)
  let τ := fun C => rankQKernelGraph C₀ C σ
  have hA₀ : A C₀ = B := by simp [A,hp₀,hbase]
  have hξ₀ : ξ C₀ = ξ₀ := by simp [ξ,angle,hp₀]
  have hθ : ContDiffAt ℝ ∞ ξ C₀ := contDiffAt_const.add (D.contDiff.contDiffAt.comp C₀ hp.self_of_nhds.1)
  have hτ : ContDiffAt ℝ ∞ τ C₀ := (schur_graphs_smooth_at_pivot C₀ C₀ hi).1.clm_apply contDiffAt_const
  have hread : ContinuousAt (fun C => s * mixedStressCovector j (ξ C) (ξ C) (τ C)) C₀ :=
    continuousAt_const.mul ((((ambientMixedAngularPencil j).continuous.continuousAt.comp hθ.continuousAt).clm_apply
      hθ.continuousAt).clm_apply hτ.continuousAt)
  have hsg := hread.eventually (isOpen_Ioi.mem_nhds (show 0 < s * mixedStressCovector j
    (ξ C₀) (ξ C₀) (τ C₀) by simpa only [hξ₀,τ,openedKernelGraph_self,mixedStressPencil_apply,mixedStressCovector_apply] using hsign))
  have hsurj : ∀ᶠ (C : S →L[ℝ] N) in 𝓝 C₀, Function.Surjective C :=
    CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds hC
  refine ⟨p,r,Q,hp₀,fun i => by simp [r,hA₀],fun i => by simp [Q,q,hA₀],?_⟩
  filter_upwards [hp,hshape,hsg,hsurj] with C hC' hpi hpos hend
  obtain ⟨hpc,hAc,hBi,hZ,hdim⟩ := hC'
  have hK : (A C).ker = (mixedStressPencil j C (ξ C)).ker :=
    shapeTrivializedPencil_ker j C₀ C hC hpi (ξ C)
  have hBr : finrank ℝ B.ker = m := by
    change finrank ℝ (mixedStressRieszPencil j C₀ ξ₀).ker = m
    rw [mixedStressRieszPencil_ker,hm]
  have hq (i : κ) : ContDiffAt ℝ ∞ (fun C => q C i) C :=
    (schur_lifted_pair_smooth B A (fun _ => a i) (fun _ => (0 : B.ker)) C hAc
      contDiffAt_const contDiffAt_const hBi).2
  have him := shape_kernel_graph_range C₀ C hC hpi
  refine ⟨hend,contDiffAt_const.add (D.contDiff.contDiffAt.comp C hpc),fun i =>
    (schur_lifted_pair_smooth B A (fun _ => (0 : B.rangeᗮ)) (fun _ => b i) C hAc
      contDiffAt_const contDiffAt_const hBi).1,
    fun i => (schur_graphs_smooth_at_pivot C₀ C hpi).1.clm_apply (hq i),
    (congrArg (fun W : Submodule ℝ (StrongDual ℝ V) => finrank ℝ W) hK).symm.trans (hdim.trans hBr),him ▸ ⟨σ,rfl⟩,hpos,?_,?_⟩
  · intro i
    change r C i ∈ (mixedStressPencil j C (ξ C)).ker
    rw [← hK]
    apply (rankQKernelGraph_mem_ker_iff B (A C) hBi (b i)).mpr
    change rankQSchur B (A C) (b i) = 0
    rw [show rankQSchur B (A C) = 0 from hZ] <;> rfl
  · intro i
    refine ⟨him ▸ ⟨q C i,rfl⟩,?_⟩
    intro β
    rw [show Q C i = rankQKernelGraph C₀ C (q C i) by rfl,
      ← shapeTrivializedPencil_read,real_inner_comm]
    change ⟪schurCokernelGraph B (A C) (a i),A C β⟫_ℝ = 0
    rw [schurCokernelGraph_inner,schurCokernelProjection_apply_pencil _ _ hBi,hZ]
    simp

theorem exists_ordinary_mark_for_nearby_shapes (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C₀ : S →L[ℝ] N) (hC : Function.Surjective C₀) (ξ₀ : StrongDual ℝ V)
    (D : P →L[ℝ] StrongDual ℝ V)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ ξ₀)).comp
      ((mixedStressRieszPencil j C₀).comp D)))
    (h₂ : finrank ℝ (mixedStressPencil j C₀ ξ₀).ker = 2)
    (b : Fin 2 → (mixedStressRieszPencil j C₀ ξ₀).ker)
    (a : Fin 2 → (mixedStressRieszPencil j C₀ ξ₀).rangeᗮ) (σ : C₀.ker) (s : ℝ)
    (hsign : 0 < s * mixedStressPencil j C₀ ξ₀ ξ₀ σ) :
    ∃ p : (S →L[ℝ] N) → P, ∃ r : (S →L[ℝ] N) → Fin 2 → StrongDual ℝ V,
      ∃ Q : (S →L[ℝ] N) → Fin 2 → S,
      let ξ := fun C => ξ₀ + D (p C)
      let τ := fun C => rankQKernelGraph C₀ C σ
      p C₀ = 0 ∧ (∀ i, r C₀ i = (b i : StrongDual ℝ V)) ∧
      (∀ i, Q C₀ i = ((a i : C₀.ker) : S)) ∧
      ∀ᶠ (C : S →L[ℝ] N) in 𝓝 C₀, Function.Surjective C ∧ ContDiffAt ℝ ∞ ξ C ∧
        (∀ i, ContDiffAt ℝ ∞ (fun C => r C i) C) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun C => Q C i) C) ∧
        finrank ℝ (mixedStressPencil j C (ξ C)).ker = 2 ∧
        τ C ∈ C.ker ∧ 0 < s * mixedStressCovector j (ξ C) (ξ C) (τ C) ∧
        (∀ i, mixedStressPencil j C (ξ C) (r C i) = 0) ∧
        ∀ i, Q C i ∈ C.ker ∧ ∀ β, mixedStressCovector j (ξ C) β (Q C i) = 0 :=
  exists_marked_frame_for_nearby_shapes j C₀ hC ξ₀ D hn h₂ b a σ s hsign

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_ordinary_angular_pivot
#print axioms CriticalEmbedding.SignedPencils.P04.exists_ordinary_mark_for_nearby_shapes
