import Upgrade.RankQSchurRank
import Upgrade.RankQSchurDifferential

/-! Differentiate the actual kernel relation using a section of the full
surjective shape. The other observation map may have a proper image.
Only the output map at the nominated point is used. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter GlobalEmbedding.Upgrade
open scoped Topology ContDiff

variable {X S A B : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A vector in the actual kernel extends to a differentiable section
of the nearby actual kernels. The upper block inverse supplies the
section; surjectivity makes its normal Schur residual zero. -/
theorem surjective_kernel_section (F : X → S →L[ℝ] A) (x : X)
    (smooth : DifferentiableAt ℝ F x) (onto : Surjective (F x)) (Q : (F x).ker) :
    ∃ σ : X → S,σ x=(Q:S) ∧ DifferentiableAt ℝ σ x ∧
      ∀ᶠ y in 𝓝 x,F y (σ y)=0 := by
  let F₀ := F x
  have pivot : (rankQBlockA F₀ F₀).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ F₀.range,rfl⟩
  have inverse := pivot.contDiffAt_map_inverse.comp F₀ (rankQBlockA_contDiff F₀).contDiffAt
  have graph : ContDiffAt ℝ ∞ (rankQKernelGraph F₀) F₀ := by
    unfold rankQKernelGraph
    exact contDiffAt_const.sub (contDiffAt_const.clm_comp
      (inverse.clm_comp (rankQBlockN_contDiff F₀).contDiffAt))
  let σ (y : X) := rankQKernelGraph F₀ (F y) Q
  have central : σ x=(Q:S) := by
    simp [σ,F₀,rankQKernelGraph]
  have differentiable : DifferentiableAt ℝ σ x :=
    ((graph.differentiableAt (by simp)).comp x smooth).clm_apply (differentiableAt_const Q)
  have nearby : ∀ᶠ y in 𝓝 x,(rankQBlockA F₀ (F y)).IsInvertible :=
    smooth.continuousAt.tendsto.eventually (rankQBlockA_eventually_isInvertible F₀)
  have orth : F₀.rangeᗮ=⊥ := by
    simp [show F₀.range=⊤ from LinearMap.range_eq_top.mpr onto]
  refine ⟨σ,central,differentiable,?_⟩
  filter_upwards [nearby] with y hy
  apply (rankQKernelGraph_mem_ker_iff F₀ (F y) hy Q).mpr
  apply Subtype.ext
  let z := rankQSchur F₀ (F y) Q
  have member : (z:A)∈(⊥ : Submodule ℝ A) := orth.le z.property
  change (z:A)=0
  simpa using member

/-- Differentiate both zero equations along the same actual kernel
section. Its derivative cancels using the full factorization at x.
The observation G is not required to be onto its ambient codomain. -/
theorem kernel_fderiv_transport
    (F : X → S →L[ℝ] A) (G : X → S →L[ℝ] B) (x : X)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (onto : Surjective (F x))
    (kernels : ∀ᶠ y in 𝓝 x,(F y).ker≤(G y).ker)
    (T : B →L[ℝ] A) (factor : F x=T.comp (G x))
    (Q : (F x).ker) (v : X) :
    (fderiv ℝ F x v) (Q:S)=T ((fderiv ℝ G x v) (Q:S)) := by
  obtain ⟨σ,central,hs,zeroF⟩ := surjective_kernel_section F x hF onto Q
  have zeroG : (fun y => G y (σ y)) =ᶠ[𝓝 x] (fun _ => (0:B)) := by
    filter_upwards [kernels,zeroF] with y kernel zero
    exact kernel zero
  have firstF := (hF.hasFDerivAt.clm_apply hs.hasFDerivAt).unique
    ((hasFDerivAt_const (0:A) x).congr_of_eventuallyEq zeroF)
  have firstG := (hG.hasFDerivAt.clm_apply hs.hasFDerivAt).unique
    ((hasFDerivAt_const (0:B) x).congr_of_eventuallyEq zeroG)
  have atF := DFunLike.congr_fun firstF v
  have atG := DFunLike.congr_fun firstG v
  change F x (fderiv ℝ σ x v)+(fderiv ℝ F x v) (σ x)=0 at atF
  change G x (fderiv ℝ σ x v)+(fderiv ℝ G x v) (σ x)=0 at atG
  rw [central] at atF atG
  have base := DFunLike.congr_fun factor (fderiv ℝ σ x v)
  change F x (fderiv ℝ σ x v)=T (G x (fderiv ℝ σ x v)) at base
  have observed := congrArg T atG
  rw [map_add,map_zero,←base] at observed
  exact add_left_cancel (atF.trans observed.symm)

/-- The identity holds as an operator on the entire original kernel,
so every original stress and every linear combination use the same map. -/
theorem kernel_fderiv_operator_transport
    (F : X → S →L[ℝ] A) (G : X → S →L[ℝ] B) (x : X)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (onto : Surjective (F x))
    (kernels : ∀ᶠ y in 𝓝 x,(F y).ker≤(G y).ker)
    (T : B →L[ℝ] A) (factor : F x=T.comp (G x)) (v : X) :
    (fderiv ℝ F x v).comp (F x).ker.subtypeL=
      T.comp ((fderiv ℝ G x v).comp (F x).ker.subtypeL) := by
  apply ContinuousLinearMap.ext
  intro Q
  exact kernel_fderiv_transport F G x hF hG onto kernels T factor Q v

/-- A paid transpose reader evaluates the same first jet on the actual
kernel. Its coefficients only need to agree at this point. -/
theorem kernel_fderiv_reader_transport
    (F : X → S →L[ℝ] A) (G : X → S →L[ℝ] B) (x : X)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (onto : Surjective (F x))
    (kernels : ∀ᶠ y in 𝓝 x,(F y).ker≤(G y).ker)
    (T : B →L[ℝ] A) (factor : F x=T.comp (G x))
    (row : A →L[ℝ] ℝ) (original : B →L[ℝ] ℝ) (transpose : row.comp T=original)
    (Q : (F x).ker) (v : X) :
    row ((fderiv ℝ F x v) (Q:S))=original ((fderiv ℝ G x v) (Q:S)) := by
  rw [kernel_fderiv_transport F G x hF hG onto kernels T factor Q v]
  exact DFunLike.congr_fun transpose ((fderiv ℝ G x v) (Q:S))

/-- Only the norm of the actual output map occurs in the comparison
price; there is no derivative of a chosen basis or output frame. -/
theorem kernel_fderiv_transport_bound
    (F : X → S →L[ℝ] A) (G : X → S →L[ℝ] B) (x : X)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (onto : Surjective (F x))
    (kernels : ∀ᶠ y in 𝓝 x,(F y).ker≤(G y).ker)
    (T : B →L[ℝ] A) (factor : F x=T.comp (G x))
    (Q : (F x).ker) (v : X) :
    ‖(fderiv ℝ F x v) (Q:S)‖≤‖T‖*‖(fderiv ℝ G x v) (Q:S)‖ := by
  rw [kernel_fderiv_transport F G x hF hG onto kernels T factor Q v]
  exact T.le_opNorm _

/-- For a smooth finite collection of physical rows the first-jet
identity is simultaneous, with no alteration of the observation map. -/
theorem kernel_fderiv_readings {I : Type*}
    (F : X → S →L[ℝ] A) (G : X → S →L[ℝ] B) (x : X)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (onto : Surjective (F x))
    (kernels : ∀ᶠ y in 𝓝 x,(F y).ker≤(G y).ker)
    (T : B →L[ℝ] A) (factor : F x=T.comp (G x))
    (row : I → A →L[ℝ] ℝ) (original : I → B →L[ℝ] ℝ)
    (transpose : ∀ i,(row i).comp T=original i) :
    ∀ i (Q : (F x).ker) (v : X),
      row i ((fderiv ℝ F x v) (Q:S))=original i ((fderiv ℝ G x v) (Q:S)) :=
  fun i Q v => kernel_fderiv_reader_transport F G x hF hG onto kernels T factor
    (row i) (original i) (transpose i) Q v

#print axioms surjective_kernel_section
#print axioms kernel_fderiv_transport
#print axioms kernel_fderiv_operator_transport
#print axioms kernel_fderiv_reader_transport

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
