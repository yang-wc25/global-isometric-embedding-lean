import CriticalEmbedding.SignedPencils.P03.MeasuredDirectionKernel
import CriticalEmbedding.SignedPencils.P03.MeasuredSignedInertia

/-!
# The same measured pencil in two actual cotangent coordinates

The native matrix election acts on the cotangent fiber of the manifold.
The registered installation is read in a Euclidean material chart. The
two bases determine the coordinate map; the numerical held table stays
fixed. In particular the whole-form rank and both direction-kernel
dimensions transfer through genuine linear equivalences.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Matrix SignedPencilScratch CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Incidence
open scoped Classical

variable {n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

private local instance {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ V)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- The coordinate identification is fixed by the two actual bases. -/
def pencilBasisCoordinates (b : Basis (Fin n) ℝ X) (c : Basis (Fin n) ℝ Y) : X ≃ₗ[ℝ] Y :=
  b.equivFun.trans c.equivFun.symm

theorem pencilBasisCoordinates_read (b : Basis (Fin n) ℝ X) (c : Basis (Fin n) ℝ Y) (x : X) :
    c.equivFun (pencilBasisCoordinates b c x)=b.equivFun x := by
  exact c.equivFun.apply_symm_apply (b.equivFun x)

/-- The same symmetric coefficient vector has the same two evaluations
in these coordinates, including all mixed entries. -/
theorem pencilStressReading_basis_change (b : Basis (Fin n) ℝ X) (c : Basis (Fin n) ℝ Y)
    (t : PencilStressCoordinates n) (x y : X) :
    pencilStressReading c t (pencilBasisCoordinates b c x) (pencilBasisCoordinates b c y)=
      pencilStressReading b t x y := by
  rw [pencilStressReading_apply,pencilStressReading_apply,
    pencilBasisCoordinates_read,pencilBasisCoordinates_read]

variable (b : Basis (Fin n) ℝ X) (c : Basis (Fin n) ℝ Y)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))

/-- Both sides are the image of exactly the same original held kernel. -/
def measuredHeldBasisEquiv : measuredHeldForms b B ≃ₗ[ℝ] measuredHeldForms c B :=
  (measuredHeldEquiv b B).symm.trans (measuredHeldEquiv c B)

@[simp] theorem measuredHeldBasisEquiv_coeff (t : B.ker) :
    measuredHeldBasisEquiv b c B (measuredHeldEquiv b B t)=measuredHeldEquiv c B t := by
  simp only [measuredHeldBasisEquiv,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem measuredHeldBasisEquiv_evaluate (Q : measuredHeldForms b B) (x y : X) :
    (measuredHeldBasisEquiv b c B Q : LinearMap.BilinForm ℝ Y)
      (pencilBasisCoordinates b c x) (pencilBasisCoordinates b c y)=
      (Q : LinearMap.BilinForm ℝ X) x y := by
  obtain ⟨t,rfl⟩ := (measuredHeldEquiv b B).surjective Q
  rw [measuredHeldBasisEquiv_coeff]
  exact pencilStressReading_basis_change b c t.val x y

/-- The entire curried form has the same rank. This uses the common
matrix in the two bases, not a bound on the rank of the held rows. -/
theorem measuredHeldBasisEquiv_rank (Q : measuredHeldForms b B) :
    finrank ℝ (measuredHeldBasisEquiv b c B Q : LinearMap.BilinForm ℝ Y).range=
      finrank ℝ (Q : LinearMap.BilinForm ℝ X).range := by
  obtain ⟨t,rfl⟩ := (measuredHeldEquiv b B).surjective Q
  rw [measuredHeldBasisEquiv_coeff]
  change finrank ℝ (pencilStressReading c t.val).range=
    finrank ℝ (pencilStressReading b t.val).range
  rw [← real_bilinear_matrix_rank c,← real_bilinear_matrix_rank b,
    measured_bilinear_toMatrix,measured_bilinear_toMatrix]

theorem measuredHeldBasisEquiv_finrank :
    finrank ℝ (measuredHeldForms c B)=finrank ℝ (measuredHeldForms b B) :=
  (measuredHeldBasisEquiv b c B).finrank_eq.symm

theorem measuredHeldBasisEquiv_signedIndex (Q : measuredHeldForms b B) (sign : ℝ) :
    signedInertiaIndex (measuredHeldBasisEquiv b c B Q : LinearMap.BilinForm ℝ Y).toQuadraticMap sign=
      signedInertiaIndex (Q : LinearMap.BilinForm ℝ X).toQuadraticMap sign := by
  have he : (measuredHeldBasisEquiv b c B Q : LinearMap.BilinForm ℝ Y).toQuadraticMap.comp
        (pencilBasisCoordinates b c).toLinearMap=(Q : LinearMap.BilinForm ℝ X).toQuadraticMap := by
    ext x
    exact measuredHeldBasisEquiv_evaluate b c B Q x x
  have h := signedInertiaIndex_comp_linearEquiv
    (measuredHeldBasisEquiv b c B Q : LinearMap.BilinForm ℝ Y).toQuadraticMap
    (pencilBasisCoordinates b c) sign
  rw [he] at h
  exact h.symm

private theorem mapped_submodule_eq {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) (P : Submodule ℝ V) (Q : Submodule ℝ W)
    (h : ∀ v : V, e v∈Q ↔ v∈P) : P.map e.toLinearMap=Q := by
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (h v).mpr hv
  · intro hw
    refine ⟨e.symm w,?_,e.apply_symm_apply w⟩
    apply (h (e.symm w)).mp
    rw [e.apply_symm_apply]
    exact hw

theorem measuredHeldBasisEquiv_single_iff (Q : measuredHeldForms b B) (u : X) :
    measuredHeldBasisEquiv b c B Q ∈
        ((measuredHeldForms c B).subtype.flip (pencilBasisCoordinates b c u)).ker ↔
      Q ∈ ((measuredHeldForms b B).subtype.flip u).ker := by
  let e := pencilBasisCoordinates b c
  change (measuredHeldBasisEquiv b c B Q : LinearMap.BilinForm ℝ Y) (e u)=0 ↔
    (Q : LinearMap.BilinForm ℝ X) u=0
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    have hv := DFunLike.congr_fun h (e v)
    change (measuredHeldBasisEquiv b c B Q : LinearMap.BilinForm ℝ Y) (e u) (e v)=0 at hv
    rw [measuredHeldBasisEquiv_evaluate] at hv
    exact hv
  · intro h
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := e.surjective v
    rw [measuredHeldBasisEquiv_evaluate]
    exact DFunLike.congr_fun h w

/-- The first direction kernel is transported as a subspace of the
original held forms. No evaluation-surjectivity condition is needed. -/
def measuredSingleKernelBasisEquiv (u : X) :
    ((measuredHeldForms b B).subtype.flip u).ker ≃ₗ[ℝ]
      ((measuredHeldForms c B).subtype.flip (pencilBasisCoordinates b c u)).ker :=
  (measuredHeldBasisEquiv b c B).ofSubmodules _ _
    (mapped_submodule_eq _ _ _ (fun Q => measuredHeldBasisEquiv_single_iff b c B Q u))

theorem measuredSingleKernelBasis_finrank (u : X) :
    finrank ℝ ((measuredHeldForms c B).subtype.flip (pencilBasisCoordinates b c u)).ker=
      finrank ℝ ((measuredHeldForms b B).subtype.flip u).ker :=
  (measuredSingleKernelBasisEquiv b c B u).finrank_eq.symm

private theorem doubleKernel_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ V)) (u v : V) (Q : W) :
    Q∈doubleStressKernel W u v ↔
      Q∈(W.subtype.flip u).ker ∧ Q∈(W.subtype.flip v).ker := by
  change ((Q : LinearMap.BilinForm ℝ V) u,(Q : LinearMap.BilinForm ℝ V) v)=(0,0) ↔
    (Q : LinearMap.BilinForm ℝ V) u=0 ∧ (Q : LinearMap.BilinForm ℝ V) v=0
  exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩

theorem measuredHeldBasisEquiv_double_iff (Q : measuredHeldForms b B) (u v : X) :
    measuredHeldBasisEquiv b c B Q ∈ doubleStressKernel (measuredHeldForms c B)
        (pencilBasisCoordinates b c u) (pencilBasisCoordinates b c v) ↔
      Q∈doubleStressKernel (measuredHeldForms b B) u v := by
  rw [doubleKernel_mem,doubleKernel_mem,
    measuredHeldBasisEquiv_single_iff,measuredHeldBasisEquiv_single_iff]

/-- The two-direction kernel uses the same two covectors on both sides. -/
def measuredDoubleKernelBasisEquiv (u v : X) :
    doubleStressKernel (measuredHeldForms b B) u v ≃ₗ[ℝ]
      doubleStressKernel (measuredHeldForms c B) (pencilBasisCoordinates b c u)
        (pencilBasisCoordinates b c v) :=
  (measuredHeldBasisEquiv b c B).ofSubmodules _ _
    (mapped_submodule_eq _ _ _ (fun Q => measuredHeldBasisEquiv_double_iff b c B Q u v))

theorem measuredDoubleKernelBasis_finrank (u v : X) :
    finrank ℝ (doubleStressKernel (measuredHeldForms c B)
        (pencilBasisCoordinates b c u) (pencilBasisCoordinates b c v))=
      finrank ℝ (doubleStressKernel (measuredHeldForms b B) u v) :=
  (measuredDoubleKernelBasisEquiv b c B u v).finrank_eq.symm

section Residual

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (R : B.ker →ₗ[ℝ] Z)

theorem measuredHeldBasisEquiv_residual (Q : measuredHeldForms b B) :
    measuredHeldResidual c B R (measuredHeldBasisEquiv b c B Q)=measuredHeldResidual b B R Q := by
  obtain ⟨t,rfl⟩ := (measuredHeldEquiv b B).surjective Q
  rw [measuredHeldBasisEquiv_coeff,measuredHeldResidual_apply,measuredHeldResidual_apply]

/-- Both residual kernels contain the same original coefficient vectors. -/
def measuredResidualBasisEquiv :
    (measuredHeldResidual b B R).ker ≃ₗ[ℝ] (measuredHeldResidual c B R).ker :=
  (measuredHeldBasisEquiv b c B).ofSubmodules _ _
    (mapped_submodule_eq _ _ _ (by
      intro Q
      change measuredHeldResidual c B R (measuredHeldBasisEquiv b c B Q)=0 ↔
        measuredHeldResidual b B R Q=0
      rw [measuredHeldBasisEquiv_residual]))

@[simp] theorem measuredResidualBasisEquiv_val (Q : (measuredHeldResidual b B R).ker) :
    (measuredResidualBasisEquiv b c B R Q : measuredHeldForms c B)=
      measuredHeldBasisEquiv b c B (Q : measuredHeldForms b B) := rfl

theorem measuredResidualBasisEquiv_rank (Q : (measuredHeldResidual b B R).ker) :
    finrank ℝ (kernelForm (measuredHeldForms c B) (measuredHeldResidual c B R)
        (measuredResidualBasisEquiv b c B R Q)).range=
      finrank ℝ (kernelForm (measuredHeldForms b B) (measuredHeldResidual b B R) Q).range := by
  exact measuredHeldBasisEquiv_rank b c B (Q : measuredHeldForms b B)

end Residual

/-- The original ordinary or pair square remains an actual row of the
same table after the cotangent coordinate change. -/
theorem isMeasuredSquare_basis_change (u : X) (h : IsMeasuredSquare b B u) :
    IsMeasuredSquare c B (pencilBasisCoordinates b c u) := by
  obtain ⟨i,a,ha,hrow⟩ := h
  refine ⟨i,a,ha,?_⟩
  intro t
  rw [pencilStressReading_basis_change]
  exact hrow t

/-- All three real estimates transfer together. The whole-form premise
belongs to the original held space, so every later residual kernel is
covered by the same bound. -/
theorem measured_held_bounds_change_basis (J R : ℕ)
    (hone : ∀ u : X, u≠0 →
      finrank ℝ ((measuredHeldForms b B).subtype.flip u).ker≤n-1+J)
    (htwo : ∀ u v : X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel (measuredHeldForms b B) u v)≤J)
    (hwhole : ∀ Q : measuredHeldForms b B, Q≠0 → R≤finrank ℝ (Q : LinearMap.BilinForm ℝ X).range) :
    (∀ u : Y, u≠0 → finrank ℝ ((measuredHeldForms c B).subtype.flip u).ker≤n-1+J) ∧
    (∀ u v : Y, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel (measuredHeldForms c B) u v)≤J) ∧
    ∀ Q : measuredHeldForms c B, Q≠0 → R≤finrank ℝ (Q : LinearMap.BilinForm ℝ Y).range := by
  let e := pencilBasisCoordinates b c
  let T := measuredHeldBasisEquiv b c B
  refine ⟨?_,?_,?_⟩
  · intro u hu
    have hu' : e.symm u≠0 := by
      intro hz
      apply hu
      calc
        u=e (e.symm u) := (e.apply_symm_apply u).symm
        _=0 := by rw [hz,map_zero]
    have hd : finrank ℝ ((measuredHeldForms c B).subtype.flip u).ker=
        finrank ℝ ((measuredHeldForms b B).subtype.flip (e.symm u)).ker := by
      have h := measuredSingleKernelBasis_finrank b c B (e.symm u)
      rw [show pencilBasisCoordinates b c (e.symm u) = u from e.apply_symm_apply u] at h
      exact h
    exact hd.trans_le (hone (e.symm u) hu')
  · intro u v h
    have hi : LinearIndependent ℝ ![e.symm u,e.symm v] := by
      convert h.map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective) using 1
      funext i
      fin_cases i <;> rfl
    have hd : finrank ℝ (doubleStressKernel (measuredHeldForms c B) u v)=
        finrank ℝ (doubleStressKernel (measuredHeldForms b B) (e.symm u) (e.symm v)) := by
      have h := measuredDoubleKernelBasis_finrank b c B (e.symm u) (e.symm v)
      rw [show pencilBasisCoordinates b c (e.symm u) = u from e.apply_symm_apply u,
          show pencilBasisCoordinates b c (e.symm v) = v from e.apply_symm_apply v] at h
      exact h
    exact hd.trans_le (htwo (e.symm u) (e.symm v) hi)
  · intro Q hQ
    have ht : T.symm Q≠0 := by
      intro hz
      apply hQ
      calc
        Q=T (T.symm Q) := (T.apply_symm_apply Q).symm
        _=0 := by rw [hz]; exact LinearMap.map_zero T.toLinearMap
    have hd := measuredHeldBasisEquiv_rank b c B (T.symm Q)
    change finrank ℝ (T (T.symm Q) : LinearMap.BilinForm ℝ Y).range=
      finrank ℝ (T.symm Q : LinearMap.BilinForm ℝ X).range at hd
    rw [T.apply_symm_apply] at hd
    exact (hwhole (T.symm Q) ht).trans_eq hd.symm

/-- The exact residual chosen by the installation inherits the same
whole-rank estimate after the local coordinate change. -/
theorem measured_residual_bounds_change_basis {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (C : (measuredHeldForms c B) →ₗ[ℝ] Z) (J R : ℕ)
    (hone : ∀ u : X, u≠0 →
      finrank ℝ ((measuredHeldForms b B).subtype.flip u).ker≤n-1+J)
    (htwo : ∀ u v : X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel (measuredHeldForms b B) u v)≤J)
    (hwhole : ∀ Q : measuredHeldForms b B, Q≠0 → R≤finrank ℝ (Q : LinearMap.BilinForm ℝ X).range) :
    (∀ u : Y, u≠0 → finrank ℝ ((measuredHeldForms c B).subtype.flip u).ker≤n-1+J) ∧
    (∀ u v : Y, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel (measuredHeldForms c B) u v)≤J) ∧
    ∀ Q : C.ker, Q≠0 → R≤finrank ℝ (kernelForm (measuredHeldForms c B) C Q).range := by
  obtain ⟨h₁,h₂,h₃⟩ := measured_held_bounds_change_basis b c B J R hone htwo hwhole
  refine ⟨h₁,h₂,?_⟩
  intro Q hQ
  have hval : (Q : measuredHeldForms c B)≠0 := fun hz => hQ (Subtype.ext hz)
  exact h₃ (Q : measuredHeldForms c B) hval

section Labels

variable {I : Type*} [Fintype I]

/-- The label span itself is transported, including at a rank-loss mark. -/
def measuredLabelSpanBasisEquiv (β : I → X) :
    span ℝ (range β) ≃ₗ[ℝ] span ℝ (range (fun i => pencilBasisCoordinates b c (β i))) :=
  (pencilBasisCoordinates b c).ofSubmodules _ _ (by
    rw [Submodule.map_span,← Set.range_comp]
    rfl)

@[simp] theorem measuredLabelSpanBasisEquiv_label (β : I → X) (i : I) :
    measuredLabelSpanBasisEquiv b c β (measuredTerminalLabel β i)=
      measuredTerminalLabel (fun k => pencilBasisCoordinates b c (β k)) i := rfl

theorem measuredLabelSpanBasis_finrank (β : I → X) :
    finrank ℝ (span ℝ (range (fun i => pencilBasisCoordinates b c (β i))))=
      finrank ℝ (span ℝ (range β)) :=
  (measuredLabelSpanBasisEquiv b c β).finrank_eq.symm

private theorem span_image_eq_top_through_equiv {V W I : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (f : I → V) (g : I → W) (hfg : ∀ i, e (f i)=g i)
    (L : Set I) (h : span ℝ (f '' L)=⊤) : span ℝ (g '' L)=⊤ := by
  have himg : e '' (f '' L)=g '' L := by
    rw [← Set.image_comp]
    have he : (e : V → W) ∘ f=g := funext hfg
    rw [he]
  calc
    span ℝ (g '' L)=(span ℝ (f '' L)).map e.toLinearMap := by
      rw [Submodule.map_span]
      exact congrArg (span ℝ) himg.symm
    _=⊤ := by rw [h,Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]

theorem measured_label_subspan_basis_change (β : I → X) (L : Finset I)
    (h : span ℝ (measuredTerminalLabel β '' (L : Set I))=⊤) :
    span ℝ (measuredTerminalLabel (fun i => pencilBasisCoordinates b c (β i)) '' (L : Set I))=⊤ :=
  span_image_eq_top_through_equiv (measuredLabelSpanBasisEquiv b c β)
    (measuredTerminalLabel β) (measuredTerminalLabel (fun i => pencilBasisCoordinates b c (β i)))
    (measuredLabelSpanBasisEquiv_label b c β) (L : Set I) h

/-- The masked square functional is the dual of the same held-space
coordinate change. The mask is kept, including an exactly zero mask. -/
theorem measured_masked_square_basis_change (β : I → X) (mask : I → ℝ) (i : I) :
    (measuredHeldBasisEquiv b c B).symm.dualMap
      (heldCubicSquare (measuredHeldForms b B) (span ℝ (range β)) (measuredTerminalLabel β) mask i)=
      heldCubicSquare (measuredHeldForms c B)
        (span ℝ (range (fun k => pencilBasisCoordinates b c (β k))))
        (measuredTerminalLabel (fun k => pencilBasisCoordinates b c (β k))) mask i := by
  let T := measuredHeldBasisEquiv b c B
  apply LinearMap.ext
  intro Q
  change mask i * (T.symm Q : LinearMap.BilinForm ℝ X) (β i) (β i)=
    mask i * (Q : LinearMap.BilinForm ℝ Y)
      (pencilBasisCoordinates b c (β i)) (pencilBasisCoordinates b c (β i))
  have h := measuredHeldBasisEquiv_evaluate b c B (T.symm Q) (β i) (β i)
  change (T (T.symm Q) : LinearMap.BilinForm ℝ Y)
    (pencilBasisCoordinates b c (β i)) (pencilBasisCoordinates b c (β i))=
      (T.symm Q : LinearMap.BilinForm ℝ X) (β i) (β i) at h
  rw [T.apply_symm_apply] at h
  exact congrArg (fun t : ℝ => mask i*t) h.symm

theorem measured_square_span_basis_change (β : I → X) (mask : I → ℝ) (L : Finset I)
    (h : span ℝ (heldCubicSquare (measuredHeldForms b B) (span ℝ (range β))
      (measuredTerminalLabel β) mask '' (L : Set I))=⊤) :
    span ℝ (heldCubicSquare (measuredHeldForms c B)
      (span ℝ (range (fun i => pencilBasisCoordinates b c (β i))))
      (measuredTerminalLabel (fun i => pencilBasisCoordinates b c (β i))) mask '' (L : Set I))=⊤ :=
  span_image_eq_top_through_equiv (measuredHeldBasisEquiv b c B).symm.dualMap
    _ _ (measured_masked_square_basis_change b c B β mask) (L : Set I) h

/-- Every label premise of the original signed-patch election is local
coordinate invariant. In particular the p-1 branch is not replaced by p. -/
theorem measured_signed_label_inputs_change_basis (β : I → X) (mask : I → ℝ) (p e l : ℕ)
    (hlow : n/20-1≤finrank ℝ (span ℝ (range β)))
    (hupp : finrank ℝ (span ℝ (range β))≤l)
    (hlabels : ∀ L : Finset I, L.card=p → span ℝ (measuredTerminalLabel β '' (L : Set I))=⊤)
    (hcount : e+p≤(Finset.univ.filter (fun i => mask i≠0)).card+1)
    (hsquares : ∀ L : Finset I, L.card=e → (∀ i∈L, mask i≠0) →
      span ℝ (heldCubicSquare (measuredHeldForms b B) (span ℝ (range β))
        (measuredTerminalLabel β) mask '' (L : Set I))=⊤) :
    let γ := fun i => pencilBasisCoordinates b c (β i)
    n/20-1≤finrank ℝ (span ℝ (range γ)) ∧ finrank ℝ (span ℝ (range γ))≤l ∧
      (∀ L : Finset I, L.card=p → span ℝ (measuredTerminalLabel γ '' (L : Set I))=⊤) ∧
      e+p≤(Finset.univ.filter (fun i => mask i≠0)).card+1 ∧
      (∀ L : Finset I, L.card=e → (∀ i∈L, mask i≠0) →
        span ℝ (heldCubicSquare (measuredHeldForms c B) (span ℝ (range γ))
          (measuredTerminalLabel γ) mask '' (L : Set I))=⊤) := by
  intro γ
  have hdim : finrank ℝ (span ℝ (range γ))=finrank ℝ (span ℝ (range β)) :=
    measuredLabelSpanBasis_finrank b c β
  refine ⟨hlow.trans_eq hdim.symm,hdim.trans_le hupp,?_,hcount,?_⟩
  · intro L hL
    exact measured_label_subspan_basis_change b c β L (hlabels L hL)
  · intro L hL hmask
    exact measured_square_span_basis_change b c B β mask L (hsquares L hL hmask)

end Labels

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.measuredHeldBasisEquiv_rank
#print axioms CriticalEmbedding.SignedPencils.P03.measuredSingleKernelBasis_finrank
#print axioms CriticalEmbedding.SignedPencils.P03.measuredDoubleKernelBasis_finrank
#print axioms CriticalEmbedding.SignedPencils.P03.measured_residual_bounds_change_basis
#print axioms CriticalEmbedding.SignedPencils.P03.measuredHeldBasisEquiv_signedIndex
#print axioms CriticalEmbedding.SignedPencils.P03.measured_signed_label_inputs_change_basis
