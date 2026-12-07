import CriticalEmbedding.SignedPencils.P03.CubicWitnessCodimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Bases

/-!
# Projective witness charts for the frozen cubic incidence

A nonzero matrix witness is rescaled using a nonzero linear coordinate.
The remaining witness parameters range over its coordinate hyperplane.
At a fixed witness the independent row equations can be solved by a right
inverse. The solved block stays invertible nearby. The formula retains
all solutions of the original equations in its image.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set Filter Topology
open scoped ContDiff

attribute [local instance] Classical.propDecidable

section Projective

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

/-- A linear pivot, a normalized base point and kernel coordinates give
the whole affine chart of a projective witness. -/
structure CubicWitnessPivot (H : Type*) (K : Type*) [Field K] [AddCommGroup H] [Module K H] where
  read : Module.Dual K H
  center : H
  normalized : read center = 1

namespace CubicWitnessPivot

def normalize (p : CubicWitnessPivot H K) (z : H) : H := (p.read z)⁻¹ • z

def chart (p : CubicWitnessPivot H K) (t : p.read.ker) : H := p.center + (t : H)

@[simp] theorem chart_read (p : CubicWitnessPivot H K) (t : p.read.ker) :
    p.read (p.chart t) = 1 := by simp [chart,p.normalized,t.property]

@[simp] theorem normalize_read (p : CubicWitnessPivot H K) (z : H) (hz : p.read z ≠ 0) :
    p.read (p.normalize z) = 1 := by simp [normalize,hz]

theorem normalize_ne_zero (p : CubicWitnessPivot H K) (z : H) (hz : p.read z ≠ 0) :
    p.normalize z ≠ 0 := fun h => one_ne_zero ((p.normalize_read z hz).symm.trans ((congrArg p.read h).trans (map_zero _)))

theorem chart_unique (p : CubicWitnessPivot H K) (z : H) (hz : p.read z = 1) :
    ∃! t : p.read.ker, p.chart t = z := by
  let t : p.read.ker := ⟨z-p.center,by simp [map_sub,hz,p.normalized]⟩
  refine ⟨t,?_,?_⟩
  · change p.center + (z-p.center) = z
    abel
  · intro t' h
    apply Subtype.ext
    change (t' : H) = z-p.center
    rw [← h]
    change (t' : H) = (p.center + (t' : H)) - p.center
    abel

theorem finrank_kernel_add_one (p : CubicWitnessPivot H K) :
    finrank K p.read.ker + 1 = finrank K H := by
  have honto : Function.Surjective p.read := fun t => ⟨t • p.center,by simp [p.normalized]⟩
  have h := p.read.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr honto,finrank_top,Module.finrank_self] at h
  omega

end CubicWitnessPivot

theorem exists_cubicWitnessPivot (z : H) (hz : z ≠ 0) :
    ∃ p : CubicWitnessPivot H K, p.read z ≠ 0 ∧ p.center = p.normalize z := by
  classical
  have h : ∃ i, (finBasis K H).coord i z ≠ 0 := by
    by_contra! hn
    apply hz
    exact (finBasis K H).equivFun.injective (by funext i; simpa using hn i)
  obtain ⟨i,hi⟩ := h
  let f := (finBasis K H).coord i
  refine ⟨⟨f,(f z)⁻¹ • z,?_⟩,hi,rfl⟩
  simp [hi,f]

end Projective

section RowPivots

variable {𝕂 : Type*} [RCLike 𝕂] {A E F : Type*}
    [NormedAddCommGroup A] [NormedSpace 𝕂 A] [FiniteDimensional 𝕂 A]
    [NormedAddCommGroup E] [NormedSpace 𝕂 E] [FiniteDimensional 𝕂 E]
    [NormedAddCommGroup F] [NormedSpace 𝕂 F] [FiniteDimensional 𝕂 F]

/-- A smooth parametrization of all solutions, with the exact number of
free row variables. The rank hypothesis is only at the center. -/
theorem exists_affine_row_pivot_chart
    (D : A → E →L[𝕂] F) (hD : ContDiff 𝕂 ∞ D) (c : A → F) (hc : ContDiff 𝕂 ∞ c)
    (a₀ : A) (hr : Function.Surjective (D a₀)) :
    ∃ (U : Set A) (lift : A × (D a₀).ker → E),
      IsOpen U ∧ a₀ ∈ U ∧ ContDiffOn 𝕂 ∞ lift (U ×ˢ univ) ∧
      (∀ a ∈ U, ∀ k, D a (lift (a,k)) + c a = 0) ∧
      (∀ a ∈ U, ∀ v, D a v + c a = 0 → ∃ k, lift (a,k) = v) ∧
      finrank 𝕂 (D a₀).ker + finrank 𝕂 F = finrank 𝕂 E := by
  obtain ⟨S,hS⟩ := (D a₀).exists_rightInverse_of_surjective hr
  let T := fun a => (D a).comp S
  have hT : ContDiff 𝕂 ∞ T := hD.clm_comp contDiff_const
  let U := {a | (T a).IsInvertible}
  have hU : IsOpen U := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hT.continuous
  have h₀ : a₀ ∈ U := by
    change ((D a₀).comp S).IsInvertible
    rw [hS]
    exact ⟨ContinuousLinearEquiv.refl 𝕂 _,rfl⟩
  let kproj (v : E) : (D a₀).ker := ⟨v - S (D a₀ v),by
    change D a₀ (v - S (D a₀ v)) = 0
    rw [map_sub,show D a₀ (S (D a₀ v)) = D a₀ v from DFunLike.congr_fun hS _,sub_self]⟩
  let lift (z : A × (D a₀).ker) := (z.2 : E) + S ((T z.1).inverse (-c z.1 - D z.1 z.2))
  have hlift : ContDiffOn 𝕂 ∞ lift (U ×ˢ univ) := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    have hu : (T z.1).IsInvertible := hz.1
    have hinv := hu.contDiffAt_map_inverse.comp z (hT.comp contDiff_fst).contDiffAt
    have hk : ContDiff 𝕂 ∞ (fun w : A × (D a₀).ker => (w.2 : E)) :=
      (D a₀).ker.subtypeL.contDiff.comp contDiff_snd
    exact hk.contDiffAt.add (S.contDiff.contDiffAt.comp z (hinv.clm_apply
      ((hc.comp contDiff_fst).contDiffAt.neg.sub
        (((hD.comp contDiff_fst).clm_apply hk).contDiffAt))))
  have hd : finrank 𝕂 (D a₀).ker + finrank 𝕂 F = finrank 𝕂 E := by
    have h := (D a₀).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hr,finrank_top] at h
    omega
  refine ⟨U,lift,hU,h₀,hlift,?_,?_,hd⟩
  · intro a ha k
    change D a ((k : E) + S ((T a).inverse (-c a-D a k))) + c a = 0
    have hu : (T a).IsInvertible := ha
    have hsur : Function.Surjective (T a) := by
      obtain ⟨e,he⟩ := hu
      simpa only [← he] using e.surjective
    have hinv (y : F) : T a ((T a).inverse y) = y := by
      obtain ⟨v,rfl⟩ := hsur y
      rw [hu.inverse_apply_self]
    rw [map_add,show D a (S ((T a).inverse (-c a-D a k))) = -c a-D a k from hinv _]
    abel
  · intro a ha v hv
    let k := kproj v
    have hm : D a v = -c a := eq_neg_of_add_eq_zero_left hv
    have hsub : -c a-D a (k : E) = T a (D a₀ v) := by
      change -c a - D a (v-S (D a₀ v)) = D a (S (D a₀ v))
      rw [map_sub,← hm]
      abel
    refine ⟨k,?_⟩
    change (k : E) + S ((T a).inverse (-c a-D a k)) = v
    rw [hsub,ha.inverse_apply_self]
    exact sub_add_cancel v _

end RowPivots

section SolveIncidence

abbrev ScalarRowCoordinates (V : Type*) [AddCommGroup V] (𝕂 : Type*)
    [Field 𝕂] [Module 𝕂 V] := Fin (finrank 𝕂 V) → 𝕂

def scalarRowCoordinates (V : Type*) [AddCommGroup V] (𝕂 : Type*)
    [Field 𝕂] [Module 𝕂 V] [FiniteDimensional 𝕂 V] :
    V ≃ₗ[𝕂] ScalarRowCoordinates V 𝕂 := (finBasis 𝕂 V).equivFun

variable {𝕂 : Type*} [RCLike 𝕂] {Θ V Y : Type*}
    [AddCommGroup Θ] [Module 𝕂 Θ] [FiniteDimensional 𝕂 Θ]
    [AddCommGroup V] [Module 𝕂 V] [FiniteDimensional 𝕂 V]
    [AddCommGroup Y] [Module 𝕂 Y] [FiniteDimensional 𝕂 Y]

def CubicWitnessPivot.chartFromCoordinates (p : CubicWitnessPivot Θ 𝕂)
    (x : ScalarRowCoordinates p.read.ker 𝕂) : Θ := p.chart ((scalarRowCoordinates p.read.ker 𝕂).symm x)

private def chartDisplacement (p : CubicWitnessPivot Θ 𝕂) :
    ScalarRowCoordinates p.read.ker 𝕂 →L[𝕂] ScalarRowCoordinates Θ 𝕂 :=
  ((scalarRowCoordinates Θ 𝕂).toLinearMap.comp (p.read.ker.subtype.comp
    (scalarRowCoordinates p.read.ker 𝕂).symm.toLinearMap)).toContinuousLinearMap

private theorem chartFromCoordinates_smooth (p : CubicWitnessPivot Θ 𝕂) :
    ContDiff 𝕂 ∞ (fun x => scalarRowCoordinates Θ 𝕂 (p.chartFromCoordinates x)) := by
  have he : (fun x => scalarRowCoordinates Θ 𝕂 (p.chartFromCoordinates x)) =
      fun x => scalarRowCoordinates Θ 𝕂 p.center + chartDisplacement p x := by
    funext x
    exact map_add _ _ _
  rw [he]
  exact contDiff_const.add (chartDisplacement p).contDiff

private def coefficientCoordinates {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
    (A : Θ →ₗ[𝕂] V →ₗ[𝕂] Y) (π : Y →ₗ[𝕂] F) :
    ScalarRowCoordinates Θ 𝕂 →L[𝕂] ScalarRowCoordinates V 𝕂 →L[𝕂] F :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (π.comp ((A ((scalarRowCoordinates Θ 𝕂).symm w)).comp
          (scalarRowCoordinates V 𝕂).symm.toLinearMap)).toContinuousLinearMap
      map_add' := fun w w' => by ext x; simp
      map_smul' := fun t w => by ext x; simp }

/-- Over one normalized projective witness neighborhood, the whole
incidence projects into a smooth image with at most
dim Θ - 1 + dim V - d parameters over the same scalar field. No distinct witness is
needed for the different row equations. -/
theorem exists_projective_row_incidence_chart
    (A : Θ →ₗ[𝕂] V →ₗ[𝕂] Y) (c : Θ →ₗ[𝕂] Y) (d : ℕ)
    (hrank : ∀ z ≠ 0, d ≤ finrank 𝕂 (A z).range) (z₀ : Θ) (hz₀ : z₀ ≠ 0) :
    ∃ (p : CubicWitnessPivot Θ 𝕂) (U : Set (ScalarRowCoordinates p.read.ker 𝕂)) (k : ℕ)
      (lift : ScalarRowCoordinates p.read.ker 𝕂 × (Fin k → 𝕂) → ScalarRowCoordinates V 𝕂),
      p.read z₀ ≠ 0 ∧ p.center = p.normalize z₀ ∧ IsOpen U ∧ 0 ∈ U ∧
      ContDiffOn 𝕂 ∞ lift (U ×ˢ univ) ∧ finrank 𝕂 p.read.ker + 1 = finrank 𝕂 Θ ∧
      k+d ≤ finrank 𝕂 V ∧ ∀ z, p.read z ≠ 0 → ∀ t ∈ U, p.chartFromCoordinates t = p.normalize z →
        ∀ v, A z v + c z = 0 → ∃ s : Fin k → 𝕂, lift (t,s) = scalarRowCoordinates V 𝕂 v := by
  classical
  obtain ⟨p,hpz,hp⟩ := exists_cubicWitnessPivot z₀ hz₀
  let A₀ := A p.center
  have hne : p.center ≠ 0 := hp.symm ▸ p.normalize_ne_zero z₀ hpz
  obtain ⟨S,hS⟩ := A₀.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr A₀.range.subtype_injective)
  let π := (scalarRowCoordinates A₀.range 𝕂).toLinearMap.comp S
  let Z := fun t => scalarRowCoordinates Θ 𝕂 (p.chartFromCoordinates t)
  let D := fun t => coefficientCoordinates A π (Z t)
  let c' := ((π.comp c).comp (scalarRowCoordinates Θ 𝕂).symm.toLinearMap).toContinuousLinearMap
  have hD : ContDiff 𝕂 ∞ D := (coefficientCoordinates A π).contDiff.comp (chartFromCoordinates_smooth p)
  have hc : ContDiff 𝕂 ∞ (fun t => c' (Z t)) := c'.contDiff.comp (chartFromCoordinates_smooth p)
  have hDapply (t) (v : V) : D t (scalarRowCoordinates V 𝕂 v) = π (A (p.chartFromCoordinates t) v) := by
    change π (A ((scalarRowCoordinates Θ 𝕂).symm ((scalarRowCoordinates Θ 𝕂) _))
      ((scalarRowCoordinates V 𝕂).symm (scalarRowCoordinates V 𝕂 v))) = _
    simp only [LinearEquiv.symm_apply_apply]
  have hcapply (t) : c' (Z t) = π (c (p.chartFromCoordinates t)) := by
    change π (c ((scalarRowCoordinates Θ 𝕂).symm ((scalarRowCoordinates Θ 𝕂) _))) = _
    rw [LinearEquiv.symm_apply_apply]
  have h0 : p.chartFromCoordinates 0 = p.center := by simp [CubicWitnessPivot.chartFromCoordinates,
    CubicWitnessPivot.chart]
  have honto : Function.Surjective (D 0) := by
    intro y
    let l := (scalarRowCoordinates A₀.range 𝕂).symm y
    obtain ⟨v,hv⟩ := l.property
    refine ⟨scalarRowCoordinates V 𝕂 v,?_⟩
    rw [hDapply,h0]
    change scalarRowCoordinates A₀.range 𝕂 (S (A₀ v)) = y
    rw [hv,show S (l : Y) = l from DFunLike.congr_fun hS l]
    exact (scalarRowCoordinates A₀.range 𝕂).apply_symm_apply _
  obtain ⟨U,ψ,hU,hU₀,hψ,_,hcover,hk⟩ := exists_affine_row_pivot_chart D hD
    (fun t => c' (Z t)) hc 0 honto
  let K₀ := (D 0).ker
  let k := finrank 𝕂 K₀
  let e := (scalarRowCoordinates K₀ 𝕂).symm.toContinuousLinearEquiv
  let pair := fun ts : ScalarRowCoordinates p.read.ker 𝕂 × (Fin k → 𝕂) => (ts.1,e ts.2)
  let lift := ψ ∘ pair
  have hpair : ContDiff 𝕂 ∞ pair := contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)
  have hlift : ContDiffOn 𝕂 ∞ lift (U ×ˢ univ) :=
    hψ.comp hpair.contDiffOn (fun x hx => ⟨hx.1,mem_univ _⟩)
  have hdim : k+d ≤ finrank 𝕂 V := by
    have h₁ := hrank p.center hne
    have hV := (scalarRowCoordinates V 𝕂).finrank_eq
    have hY := (scalarRowCoordinates A₀.range 𝕂).finrank_eq
    change k + finrank 𝕂 (ScalarRowCoordinates A₀.range 𝕂) = finrank 𝕂 (ScalarRowCoordinates V 𝕂) at hk
    change d ≤ finrank 𝕂 A₀.range at h₁
    omega
  refine ⟨p,U,k,lift,hpz,hp,hU,hU₀,hlift,p.finrank_kernel_add_one,hdim,?_⟩
  intro z hz t ht htz v hv
  have hn : A (p.normalize z) v + c (p.normalize z) = 0 := by
    simpa only [CubicWitnessPivot.normalize,map_smul,LinearMap.smul_apply,← smul_add,hv,smul_zero]
  have hsol : D t (scalarRowCoordinates V 𝕂 v) + c' (Z t) = 0 := by
    rw [hDapply,hcapply,← map_add,htz,hn,map_zero]
  obtain ⟨k₀,hk₀⟩ := hcover t ht _ hsol
  exact ⟨e.symm k₀,by simpa only [lift,pair,Function.comp_apply,e.apply_symm_apply] using hk₀⟩

private def pivotRemainder (a : CubicWitnessPivot Θ 𝕂) : Θ →ₗ[𝕂] a.read.ker :=
  (LinearMap.id - a.read.smulRight a.center).codRestrict _ (fun z => by
    change a.read (z-a.read z • a.center) = 0
    simp [a.normalized])

private theorem pivotRemainder_center (a : CubicWitnessPivot Θ 𝕂) :
    pivotRemainder a a.center = 0 := by
  apply Subtype.ext
  change a.center - a.read a.center • a.center = 0
  rw [a.normalized,one_smul,sub_self]

/-- Return the normalized free coordinates of every nearby witness, in
one common ambient witness-coordinate neighborhood. -/
theorem exists_witness_coordinate_neighborhood (a : CubicWitnessPivot Θ 𝕂)
    (z₀ : Θ) (hz₀ : a.read z₀ ≠ 0) (hcenter : a.center = a.normalize z₀)
    (U : Set (ScalarRowCoordinates a.read.ker 𝕂)) (hU : IsOpen U) (hU₀ : 0 ∈ U) :
    ∃ O : Set (ScalarRowCoordinates Θ 𝕂), IsOpen O ∧ scalarRowCoordinates Θ 𝕂 z₀ ∈ O ∧
      ∀ z, scalarRowCoordinates Θ 𝕂 z ∈ O → a.read z ≠ 0 ∧
        ∃ t ∈ U, a.chartFromCoordinates t = a.normalize z := by
  let ρ := scalarRowCoordinates Θ 𝕂
  let η := scalarRowCoordinates a.read.ker 𝕂
  let eval := (a.read.comp ρ.symm.toLinearMap).toContinuousLinearMap
  let line := ((η.toLinearMap.comp (pivotRemainder a)).comp ρ.symm.toLinearMap).toContinuousLinearMap
  let free := fun w => (eval w)⁻¹ • line w
  have hev (z : Θ) : eval (ρ z) = a.read z := congrArg a.read (ρ.symm_apply_apply z)
  have hline (z : Θ) : line (ρ z) = η (pivotRemainder a z) :=
    congrArg (fun s => η (pivotRemainder a s)) (ρ.symm_apply_apply z)
  have hfree (z : Θ) : free (ρ z) = η (pivotRemainder a (a.normalize z)) := by
    change (eval (ρ z))⁻¹ • line (ρ z) = _
    rw [hev,hline]
    simp [CubicWitnessPivot.normalize]
  have h0 : free (ρ z₀) = 0 := by rw [hfree,← hcenter,pivotRemainder_center,map_zero]
  have hev₀ : eval (ρ z₀) ≠ 0 := (hev z₀).trans_ne hz₀
  have hc : ContinuousAt free (ρ z₀) := (eval.continuous.continuousAt.inv₀ hev₀).smul
    line.continuous.continuousAt
  have hnear : ∀ᶠ w in 𝓝 (ρ z₀), eval w ≠ 0 ∧ free w ∈ U :=
    (eval.continuous.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hev₀)).and
      (hc.eventually (hU.mem_nhds (h0.symm ▸ hU₀)))
  obtain ⟨O,hO,ho,hmem⟩ := mem_nhds_iff.mp hnear
  refine ⟨O,ho,hmem,?_⟩
  intro z hz
  obtain ⟨hval,ht⟩ := hO hz
  have he : a.read z ≠ 0 := (hev z).symm.trans_ne hval
  refine ⟨he,free (ρ z),ht,?_⟩
  rw [hfree]
  change a.center + ((η.symm (η (pivotRemainder a (a.normalize z)))) : Θ) = _
  rw [η.symm_apply_apply]
  change a.center + (a.normalize z - a.read (a.normalize z) • a.center) = _
  rw [a.normalize_read z he,one_smul]
  abel

end SolveIncidence

/-- Complex coordinates retain their existing public notation. -/
abbrev RowCoordinates (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  ScalarRowCoordinates V ℂ

def rowCoordinates (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    V ≃ₗ[ℂ] RowCoordinates V := scalarRowCoordinates V ℂ

section ActualFrozenRows

variable {X J : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] [Fintype J]
    {r : ℕ} (W : Submodule ℂ (LinearMap.BilinForm ℂ X)) (P : Submodule ℂ X)
    (β : J → P) (mask : J → ℂ)

abbrev CubicWitnessSpace (r : ℕ) := ((Fin 2 × Fin r) → ℂ) →ₗ[ℂ] (Fin r → ℂ)

theorem cubicWitnessSpace_finrank (r : ℕ) : finrank ℂ (CubicWitnessSpace r) = 2*r*r := by
  change finrank ℂ (((Fin 2 × Fin r) → ℂ) →ₗ[ℂ] (Fin r → ℂ)) = _
  rw [← ((Pi.basisFun ℂ (Fin 2 × Fin r)).constr (M' := Fin r → ℂ) ℂ).finrank_eq]
  simp [Module.finrank_pi_fintype,Nat.mul_assoc]

private def cubicReadoutLinear (b : Fin 2 → X) (Q : Fin r → W) :
    CubicWitnessSpace r →ₗ[ℂ] (J → ℂ) where
  toFun Λ := cubicWitnessReadout W P β mask b Λ Q
  map_add' f g := by ext j; simp [cubicWitnessReadout,add_mul,Finset.sum_add_distrib]
  map_smul' t f := by ext j; simp [cubicWitnessReadout,Finset.mul_sum,mul_assoc]

private def cubicVariationLinear (b : Fin 2 → X) (Q : Fin r → W) (V : Submodule ℂ W) :
    CubicWitnessSpace r →ₗ[ℂ] (Fin r → V) →ₗ[ℂ] (J → ℂ) where
  toFun Λ := cubicWitnessVariation W P β mask V (fun j => Λ (mixedCubicScores W P Q b (β j)))
  map_add' f g := by
    ext v j
    simp [cubicWitnessVariation_apply,add_mul,Finset.sum_add_distrib]
  map_smul' t f := by
    ext v j
    simp [cubicWitnessVariation_apply,Finset.mul_sum,mul_assoc]

/-- A neighborhood of an actual nonzero projective witness has a smooth
row-parametrization of the frozen cubic failure. The source has at most
2 r² - 1 witness dimensions and r dim V₀ - dim V₀ row dimensions. -/
theorem exists_frozen_cubic_witness_chart {η : Type*}
    (X₀ : Submodule ℂ W) (u : X) (R : η → X) (pick : Fin 2 ↪ η) (Q : Fin r → W)
    (hschur : Function.Surjective (restrictedCubicSchur W P Q R))
    (p e : ℕ) (hgeneral : ∀ T : Finset J, T.card = p → span ℂ (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℂ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤)
    (z₀ : CubicWitnessSpace r) (hz₀ : z₀ ≠ 0) :
    let b := R ∘ pick
    let V := frozenCubicRows W P X₀ u b
    ∃ (a : CubicWitnessPivot (CubicWitnessSpace r) ℂ)
      (U : Set (RowCoordinates a.read.ker)) (k : ℕ)
      (lift : RowCoordinates a.read.ker × (Fin k → ℂ) → RowCoordinates (Fin r → V)),
      a.read z₀ ≠ 0 ∧ a.center = a.normalize z₀ ∧ IsOpen U ∧ 0 ∈ U ∧
      ContDiffOn ℂ ∞ lift (U ×ˢ univ) ∧ finrank ℂ a.read.ker + 1 = 2*r*r ∧
      k + finrank ℂ V ≤ r * finrank ℂ V ∧
      ∀ Λ, a.read Λ ≠ 0 → ∀ t ∈ U, a.chartFromCoordinates t = a.normalize Λ →
        ∀ v : Fin r → V, cubicWitnessReadout W P β mask b Λ (fun i => Q i + (v i : W)) = 0 →
          ∃ s : Fin k → ℂ, lift (t,s) = rowCoordinates (Fin r → V) v := by
  classical
  let b := R ∘ pick
  let V := frozenCubicRows W P X₀ u b
  let A := cubicVariationLinear W P β mask b Q V
  let c := cubicReadoutLinear W P β mask b Q
  have hrank (Λ : CubicWitnessSpace r) (hΛ : Λ ≠ 0) :
      finrank ℂ V ≤ finrank ℂ (A Λ).range := by
    have h := (fixed_cubic_witness_codimension W P β mask X₀ u R pick Q hschur Λ hΛ
      p e hgeneral hbudget herase).1
    have hnull := (A Λ).finrank_range_add_finrank_ker
    change finrank ℂ V + finrank ℂ (A Λ).ker ≤ finrank ℂ (Fin r → V) at h
    omega
  obtain ⟨a,U,k,lift,ha,hcenter,hU,hU₀,hsmooth,hw,hk,hcover⟩ :=
    exists_projective_row_incidence_chart A c (finrank ℂ V) hrank z₀ hz₀
  refine ⟨a,U,k,lift,ha,hcenter,hU,hU₀,hsmooth,hw.trans (cubicWitnessSpace_finrank r),?_,?_⟩
  · simpa [Module.finrank_pi_fintype] using hk
  · intro Λ hΛ t ht htz v hv
    apply hcover Λ hΛ t ht htz v
    rw [cubicWitnessReadout_add_frozen] at hv
    exact (add_comm _ _).trans hv

/-- A Euclidean complex row chart whose *open ambient witness
neighborhood* includes every sufficiently close witness, after scaling. -/
private theorem exists_frozen_chart_in_witness_neighborhood {η : Type*}
    (X₀ : Submodule ℂ W) (u : X) (R : η → X) (pick : Fin 2 ↪ η) (Q : Fin r → W)
    (hschur : Function.Surjective (restrictedCubicSchur W P Q R))
    (p e : ℕ) (hgeneral : ∀ T : Finset J, T.card = p → span ℂ (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℂ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤)
    (z₀ : CubicWitnessSpace r) (hz₀ : z₀ ≠ 0) :
    let b := R ∘ pick
    let V := frozenCubicRows W P X₀ u b
    ∃ (O : Set (RowCoordinates (CubicWitnessSpace r))) (m : ℕ) (U : Set (Fin m → ℂ))
      (f : (Fin m → ℂ) → RowCoordinates (Fin r → V)),
      IsOpen O ∧ rowCoordinates (CubicWitnessSpace r) z₀ ∈ O ∧ IsOpen U ∧
      ContDiffOn ℂ ∞ f U ∧ m + finrank ℂ V + 1 ≤ r*finrank ℂ V + 2*r*r ∧
      ∀ Λ, rowCoordinates (CubicWitnessSpace r) Λ ∈ O → ∀ v : Fin r → V,
        cubicWitnessReadout W P β mask b Λ (fun i => Q i + (v i : W)) = 0 →
        rowCoordinates (Fin r → V) v ∈ f '' U := by
  obtain ⟨a,U,k,lift,ha,hcenter,hU,hU₀,hsm,hw,hk,hcover⟩ :=
    exists_frozen_cubic_witness_chart W P β mask X₀ u R pick Q hschur p e hgeneral
      hbudget herase z₀ hz₀
  obtain ⟨O,ho,ho₀,hcoord⟩ := exists_witness_coordinate_neighborhood a z₀ ha hcenter U hU hU₀
  let V := frozenCubicRows W P X₀ u (R ∘ pick)
  let Z := RowCoordinates a.read.ker × (Fin k → ℂ)
  let N := (rowCoordinates Z).symm.toContinuousLinearEquiv
  let U' := N ⁻¹' (U ×ˢ univ)
  have hN : finrank ℂ Z = finrank ℂ a.read.ker+k := by
    change finrank ℂ (RowCoordinates a.read.ker × (Fin k → ℂ)) = _
    rw [Module.finrank_prod,← (rowCoordinates a.read.ker).finrank_eq]
    simp
  refine ⟨O,finrank ℂ Z,U',lift ∘ N,ho,ho₀,(hU.prod isOpen_univ).preimage N.continuous,
    hsm.comp N.contDiff.contDiffOn (fun _ hx => hx),by omega,?_⟩
  intro Λ hΛ v hv
  obtain ⟨hne,t,ht,he⟩ := hcoord Λ hΛ
  obtain ⟨s,hs⟩ := hcover Λ hne t ht he v hv
  refine ⟨N.symm (t,s),?_,?_⟩
  · change N (N.symm (t,s)) ∈ U ×ˢ univ
    rw [N.apply_symm_apply]
    exact ⟨ht,mem_univ _⟩
  · simpa only [Function.comp_apply,N.apply_symm_apply] using hs

/-- Countably many genuine smooth images cover the frozen bad row
variations, with the projective witness dimensions already charged.
The index set is allowed to be empty when there are no nonzero witnesses. -/
theorem frozen_cubic_bad_countable_charts {η : Type*}
    (X₀ : Submodule ℂ W) (u : X) (R : η → X) (pick : Fin 2 ↪ η) (Q : Fin r → W)
    (hschur : Function.Surjective (restrictedCubicSchur W P Q R))
    (p e : ℕ) (hgeneral : ∀ T : Finset J, T.card = p → span ℂ (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℂ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤) :
    let b := R ∘ pick
    let V := frozenCubicRows W P X₀ u b
    ∃ (S : Set {z : CubicWitnessSpace r // z ≠ 0}) (m : S → ℕ)
      (U : ∀ i, Set (Fin (m i) → ℂ))
      (f : ∀ i, (Fin (m i) → ℂ) → RowCoordinates (Fin r → V)), S.Countable ∧
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℂ ∞ (f i) (U i) ∧
        m i + finrank ℂ V + 1 ≤ r*finrank ℂ V + 2*r*r) ∧
      ∀ v : Fin r → V,
        span ℂ (range (stressCubicColumn W P β mask b (fun a => Q a + (v a : W)))) ≠ ⊤ →
          ∃ i, rowCoordinates (Fin r → V) v ∈ f i '' U i := by
  classical
  let Z := {z : CubicWitnessSpace r // z ≠ 0}
  choose O m U f ho hcenter hopen hs hdim hcover using fun z : Z =>
    exists_frozen_chart_in_witness_neighborhood W P β mask X₀ u R pick Q hschur p e hgeneral
      hbudget herase z.val z.property
  obtain ⟨S,hS,hunion⟩ := TopologicalSpace.SecondCountableTopology.isOpen_iUnion_countable O ho
  refine ⟨S,fun i => m i.val,fun i => U i.val,fun i => f i.val,hS,
    fun i => ⟨hopen i.val,hs i.val,hdim i.val⟩,?_⟩
  intro v hv
  obtain ⟨Λ,hΛ,he⟩ := exists_matrixWitness_of_bad_stressCubicColumn W P β mask (R ∘ pick)
    (fun a => Q a + (v a : W)) hv
  let z : Z := ⟨Λ,hΛ⟩
  have hc : rowCoordinates (CubicWitnessSpace r) Λ ∈ ⋃ i ∈ S, O i := by
    rw [hunion]
    exact mem_iUnion.mpr ⟨z,hcenter z⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc
  obtain ⟨hiS,hiO⟩ := mem_iUnion.mp hi
  exact ⟨⟨i,hiS⟩,hcover i Λ hiO v he⟩

end ActualFrozenRows

end CriticalEmbedding.SignedPencils.P03
