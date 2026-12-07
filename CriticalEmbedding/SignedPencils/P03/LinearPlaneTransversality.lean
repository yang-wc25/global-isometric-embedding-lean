import CriticalEmbedding.NewBatch10.FirstJetRegularZeros
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Transversality in the parameters of an actual linear plane

An affine chart of the source presents a plane as the map y ↦ T(1,y).
At every y the plane parameter determines its value and first derivative
independently. The first-jet regular-zero theorem then works for the
linear frames themselves, simultaneously on countably many charts.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Filter Topology MeasureTheory
open scoped ContDiff

variable {V Y X Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

def linearPlaneAffine (e : (ℝ × Y) ≃L[ℝ] V) (T : V →L[ℝ] X) (y : Y) : X :=
  T (e (1,y))

def linearPlaneDerivative (e : (ℝ × Y) ≃L[ℝ] V) (T : V →L[ℝ] X) : Y →L[ℝ] X :=
  T.comp (e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Y))

theorem linearPlaneAffine_hasFDerivAt (e : (ℝ × Y) ≃L[ℝ] V) (T : V →L[ℝ] X) (y : Y) :
    HasFDerivAt (linearPlaneAffine e T) (linearPlaneDerivative e T) y :=
  T.hasFDerivAt.comp y (e.toContinuousLinearMap.hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (1 : ℝ) y))

/-- Value and first derivative form coordinates for the linear parameter.
The inverse sends (v,A) to the map (t,z) ↦ t • (v - A y) + A z. -/
def linearPlaneJetEquiv (e : (ℝ × Y) ≃L[ℝ] V) (y : Y) :
    (V →L[ℝ] X) ≃L[ℝ] X × (Y →L[ℝ] X) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun T => (linearPlaneAffine e T y,linearPlaneDerivative e T)
    invFun := fun w => (((ContinuousLinearMap.id ℝ ℝ).smulRight (w.1 - w.2 y)).coprod w.2).comp
      e.symm.toContinuousLinearMap
    map_add' := by
      intro A B
      apply Prod.ext
      · rfl
      · ext z
        rfl
    map_smul' := by
      intro c A
      apply Prod.ext
      · rfl
      · ext z
        rfl
    left_inv := by
      intro T
      apply ContinuousLinearMap.ext
      intro v
      obtain ⟨⟨t,z⟩,rfl⟩ := e.surjective v
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
      change t • (T (e (1,y)) - T (e (0,y))) + T (e (0,z)) = T (e (t,z))
      have hsub : ((1 : ℝ),y) - (0,y) = (1,0) := by ext <;> simp
      have hadd : t • ((1 : ℝ),(0 : Y)) + (0,z) = (t,z) := by ext <;> simp
      rw [← map_sub,← map_sub,hsub,← map_smul,← map_smul,← map_add,← map_add,hadd]
    right_inv := by
      rintro ⟨v,A⟩
      apply Prod.ext
      · change (((ContinuousLinearMap.id ℝ ℝ).smulRight (v-A y)).coprod A) (e.symm (e (1,y))) = v
        rw [e.symm_apply_apply]
        change (1 : ℝ) • (v-A y) + A y = v
        simp
      · apply ContinuousLinearMap.ext
        intro z
        change (((ContinuousLinearMap.id ℝ ℝ).smulRight (v-A y)).coprod A) (e.symm (e (0,z))) = A z
        rw [e.symm_apply_apply]
        change (0 : ℝ) • (v-A y) + A z = A z
        simp }

/-- Lebesgue coordinates for all linear maps from the same source to the
same material space. They do not depend on the chosen affine chart. -/
def linearFrameCoordinates (V X : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    (Fin (finrank ℝ (V →L[ℝ] X)) → ℝ) ≃L[ℝ] (V →L[ℝ] X) :=
  (finBasis ℝ (V →L[ℝ] X)).equivFun.toContinuousLinearEquiv.symm

theorem ae_linearPlaneAffine_transverse
    (e : (ℝ × Y) ≃L[ℝ] V) (U : Set X) (hU : IsOpen U)
    (ρ : X → Z) (hρ : ContDiffOn ℝ ∞ ρ U) (hsub : ∀ x ∈ U, Function.Surjective (fderiv ℝ ρ x)) :
    ∀ᵐ θ : Fin (finrank ℝ (V →L[ℝ] X)) → ℝ ∂volume,
      ∀ y : Y, linearPlaneAffine e (linearFrameCoordinates V X θ) y ∈ U →
        ρ (linearPlaneAffine e (linearFrameCoordinates V X θ) y) = 0 →
        Function.Surjective (fderiv ℝ (ρ ∘ linearPlaneAffine e (linearFrameCoordinates V X θ)) y) := by
  let P := Fin (finrank ℝ (V →L[ℝ] X)) → ℝ
  let κ := linearFrameCoordinates V X
  let f := fun (θ : P) => linearPlaneAffine e (κ θ)
  let Ω := {z : P × Y | f z.1 z.2 ∈ U}
  have hv : ContDiff ℝ ∞ (fun z : P × Y => f z.1 z.2) :=
    (κ.contDiff.comp contDiff_fst).clm_apply
      (e.contDiff.comp (contDiff_const.prodMk contDiff_snd))
  have ho : IsOpen Ω := hU.preimage hv.continuous
  have hder (θ : P) (y : Y) : fderiv ℝ (f θ) y = linearPlaneDerivative e (κ θ) :=
    (linearPlaneAffine_hasFDerivAt e (κ θ) y).fderiv
  have hj : ContDiff ℝ ∞ (fun z : P × Y => (f z.1 z.2,fderiv ℝ (f z.1) z.2)) := by
    simp_rw [hder]
    exact hv.prodMk ((κ.contDiff.comp contDiff_fst).clm_comp
      (contDiff_const (c := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Y))))
  apply CriticalEmbedding.NewBatch10.ae_surjective_fderiv_comp_at_zero_of_firstJet_submersion
    Ω ho U hU f hj.contDiffOn ρ hρ (fun _ h => h) hsub
  intro θ y _ _ _
  let E := κ.trans (linearPlaneJetEquiv (X := X) e y)
  have hfun : (fun θ : P => (f θ y,fderiv ℝ (f θ) y)) = E := by
    funext θ
    rw [hder]
    rfl
  rw [hfun,E.hasFDerivAt.fderiv]
  exact E.surjective

section Families

variable {ι : Type*} [Countable ι] (Y₁ Z₁ : ι → Type*)
    [∀ i, NormedAddCommGroup (Y₁ i)] [∀ i, NormedSpace ℝ (Y₁ i)] [∀ i, FiniteDimensional ℝ (Y₁ i)]
    [∀ i, NormedAddCommGroup (Z₁ i)] [∀ i, NormedSpace ℝ (Z₁ i)] [∀ i, FiniteDimensional ℝ (Z₁ i)]
    (e : ∀ i, (ℝ × Y₁ i) ≃L[ℝ] V) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (ρ : ∀ i, X → Z₁ i) (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (U i))
    (hsub : ∀ i x, x ∈ U i → Function.Surjective (fderiv ℝ (ρ i) x))

include hU hρ hsub

/-- The same linear frame is transverse to the entire countable list of
smooth zero charts. Its parameter may be required to lie in any given
nonempty open set, including one of injective definite frames. -/
theorem exists_linearFrame_transverse_in_open (O : Set (V →L[ℝ] X))
    (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ T ∈ O, ∀ i y, linearPlaneAffine (e i) T y ∈ U i → ρ i (linearPlaneAffine (e i) T y) = 0 →
      Function.Surjective (fderiv ℝ (ρ i ∘ linearPlaneAffine (e i) T) y) := by
  let κ := linearFrameCoordinates V X
  have hgood : ∀ᵐ θ ∂volume, ∀ i y, linearPlaneAffine (e i) (κ θ) y ∈ U i →
      ρ i (linearPlaneAffine (e i) (κ θ) y) = 0 →
      Function.Surjective (fderiv ℝ (ρ i ∘ linearPlaneAffine (e i) (κ θ)) y) :=
    ae_all_iff.mpr fun i => ae_linearPlaneAffine_transverse (e i) (U i) (hU i) (ρ i) (hρ i) (hsub i)
  have hpos := (hO.preimage κ.continuous).measure_pos volume (hne.preimage κ.surjective)
  obtain ⟨θ,hθ,hgoodθ⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' (ae_restrict_of_ae hgood)
  exact ⟨κ θ,hθ,hgoodθ⟩

end Families

section Projective

abbrev linearFrameCoordinateKernel {k : ℕ} (i : Fin k) :=
  (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).ker

/-- Split off one chosen coordinate of a frame coefficient. The other
coordinates form the actual kernel of that coordinate projection. -/
def linearFrameCoordinateSplit {k : ℕ} (i : Fin k) :
    (ℝ × linearFrameCoordinateKernel i) ≃L[ℝ] (Fin k → ℝ) :=
  let δ : Fin k → ℝ := fun j => if j = i then 1 else 0
  have hδ : δ i = 1 := if_pos rfl
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => z.1 • δ + (z.2 : Fin k → ℝ)
    invFun := fun x => (x i,⟨x-x i • δ,by
      change x i - x i * δ i = 0
      rw [hδ,mul_one,sub_self]⟩)
    left_inv := by
      rintro ⟨t,z⟩
      have hz : (z : Fin k → ℝ) i = 0 := z.property
      have h : (t • δ + (z : Fin k → ℝ)) i = t := by
        change t * δ i + (z : Fin k → ℝ) i = t
        rw [hδ,hz,mul_one,add_zero]
      apply Prod.ext
      · exact h
      · apply Subtype.ext
        change t • δ + (z : Fin k → ℝ) - (t • δ + (z : Fin k → ℝ)) i • δ = _
        rw [h]
        abel
    right_inv := by
      intro x
      change x i • δ + (x - x i • δ) = x
      abel
    map_add' := by
      rintro ⟨t,z⟩ ⟨s,w⟩
      change (t+s) • δ + ((z:Fin k → ℝ)+(w:Fin k → ℝ)) =
        (t • δ + (z : Fin k → ℝ)) + (s • δ + (w : Fin k → ℝ))
      rw [add_smul]
      abel
    map_smul' := by
      rintro c ⟨t,z⟩
      change (c*t) • δ + c • (z : Fin k → ℝ) = c • (t • δ + (z : Fin k → ℝ))
      rw [smul_add,smul_smul] }

theorem exists_linearFrame_projective_representative {k : ℕ} (x : Fin k → ℝ) (hx : x ≠ 0) :
    ∃ (i : Fin k) (y : linearFrameCoordinateKernel i) (t : ℝ), t ≠ 0 ∧
      x = t • linearFrameCoordinateSplit i (1,y) := by
  have hn : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i,hi⟩ := hn
  let e := linearFrameCoordinateSplit i
  let z := (e.symm x).2
  refine ⟨i,(x i)⁻¹ • z,x i,hi,?_⟩
  change x = x i • e (1,(x i)⁻¹ • z)
  rw [← e.map_smul]
  have hs : x i • ((1 : ℝ),(x i)⁻¹ • z) = e.symm x := by
    apply Prod.ext
    · change x i * 1 = x i
      exact mul_one _
    · change x i • ((x i)⁻¹ • z) = z
      simp [smul_smul,hi]
  rw [hs,e.apply_symm_apply]

/-- Differentiate the actual scalar homogeneity relation in the material
argument. This also applies to degree-one Schur coordinates and to
equal-degree systems of homogeneous minors. -/
theorem homogeneousChart_fderiv_smul
    (U : Set X) (hU : IsOpen U) (ρ : X → Z) (hρ : ContDiffOn ℝ ∞ ρ U)
    (m : ℕ) (hscale : ∀ t : ℝ, t ≠ 0 → ∀ x ∈ U, ρ (t • x) = t^m • ρ x)
    {x : X} (hx : x ∈ U) {t : ℝ} (ht : t ≠ 0) (htx : t • x ∈ U) (v : X) :
    fderiv ℝ ρ (t • x) (t • v) = t^m • fderiv ℝ ρ x v := by
  have hρx := ((hρ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hρt := ((hρ.contDiffAt (hU.mem_nhds htx)).differentiableAt (by simp)).hasFDerivAt
  have hs := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul t
  have he : (fun z => ρ (t • z)) =ᶠ[𝓝 x] (fun z => t^m • ρ z) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact hscale t ht z hz
  have h := (hρt.comp (f := fun z => t • z) x hs).unique
    ((hρx.const_smul (t^m)).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun h v

/-- One frame in the specified open set works at every nonzero source
coefficient and for every conic regular chart. Both signs of the radial
scale are included. -/
theorem ae_linearFrame_transverse_conic_charts
    {k : ℕ} {ι : Type*} [Countable ι] (Z₁ : ι → Type*)
    [∀ i, NormedAddCommGroup (Z₁ i)] [∀ i, NormedSpace ℝ (Z₁ i)] [∀ i, FiniteDimensional ℝ (Z₁ i)]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (ρ : ∀ i, X → Z₁ i)
    (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (U i)) (hsub : ∀ i x, x ∈ U i →
      Function.Surjective (fderiv ℝ (ρ i) x)) (m : ι → ℕ)
    (hcone : ∀ i (t : ℝ), t ≠ 0 → ∀ x, t • x ∈ U i ↔ x ∈ U i)
    (hscale : ∀ i (t : ℝ), t ≠ 0 → ∀ x ∈ U i, ρ i (t • x) = t^(m i) • ρ i x)
    : ∀ᵐ θ : (Fin (finrank ℝ ((Fin k → ℝ) →L[ℝ] X)) → ℝ) ∂volume,
      let T := linearFrameCoordinates (Fin k → ℝ) X θ
      ∀ i (w : Fin k → ℝ), w ≠ 0 → T w ∈ U i → ρ i (T w) = 0 →
        Function.Surjective ((fderiv ℝ (ρ i) (T w)).comp T) := by
  classical
  let κ := linearFrameCoordinates (Fin k → ℝ) X
  have hgood : ∀ᵐ θ ∂volume, ∀ j : Fin k × ι, ∀ y : linearFrameCoordinateKernel j.1,
      linearPlaneAffine (linearFrameCoordinateSplit j.1) (κ θ) y ∈ U j.2 →
      ρ j.2 (linearPlaneAffine (linearFrameCoordinateSplit j.1) (κ θ) y) = 0 →
      Function.Surjective (fderiv ℝ (ρ j.2 ∘ linearPlaneAffine (linearFrameCoordinateSplit j.1) (κ θ)) y) :=
    ae_all_iff.mpr fun j => ae_linearPlaneAffine_transverse
      (linearFrameCoordinateSplit j.1) (U j.2) (hU j.2) (ρ j.2) (hρ j.2) (hsub j.2)
  filter_upwards [hgood] with θ hreg
  let T := κ θ
  change ∀ i (w : Fin k → ℝ), w ≠ 0 → T w ∈ U i → ρ i (T w) = 0 →
    Function.Surjective ((fderiv ℝ (ρ i) (T w)).comp T)
  intro i w hw hUi hz
  obtain ⟨j,y,t,ht,rfl⟩ := exists_linearFrame_projective_representative w hw
  let e := linearFrameCoordinateSplit j
  let x := linearPlaneAffine e T y
  have heval : T (t • linearFrameCoordinateSplit j (1,y)) = t • x :=
    T.map_smul t (linearFrameCoordinateSplit j (1,y))
  have htx : t • x ∈ U i := heval ▸ hUi
  have hx := (hcone i t ht x).mp htx
  have hzero : ρ i x = 0 := by
    have htz : ρ i (t • x) = 0 := (congrArg (ρ i) heval).symm.trans hz
    have hh : t^(m i) • ρ i x = 0 := (hscale i t ht x hx).symm.trans htz
    exact (smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ ht)
  have hsur := hreg (j,i) y hx hzero
  have hd := (((hρ i).contDiffAt ((hU i).mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt.comp y (linearPlaneAffine_hasFDerivAt e T y)
  change Function.Surjective (fderiv ℝ (ρ i ∘ linearPlaneAffine e T) y) at hsur
  rw [hd.fderiv] at hsur
  intro z
  obtain ⟨v,hv⟩ := hsur ((t^(m i))⁻¹ • z)
  change fderiv ℝ (ρ i) x (T (e (0,v))) = (t^(m i))⁻¹ • z at hv
  refine ⟨t • e (0,v),?_⟩
  change fderiv ℝ (ρ i) (T (t • e (1,y))) (T (t • e (0,v))) = z
  rw [map_smul,map_smul]
  change fderiv ℝ (ρ i) (t • x) (t • T (e (0,v))) = z
  rw [homogeneousChart_fderiv_smul (U i) (hU i) (ρ i) (hρ i) (m i) (hscale i) hx ht htx,hv]
  simp [smul_smul,pow_ne_zero _ ht]


/-- Intersect the simultaneous full-measure set of conically transverse
frames with an arbitrary nonempty open family. -/
theorem exists_linearFrame_transverse_conic_charts
    {k : ℕ} {ι : Type*} [Countable ι] (Z₁ : ι → Type*)
    [∀ i, NormedAddCommGroup (Z₁ i)] [∀ i, NormedSpace ℝ (Z₁ i)] [∀ i, FiniteDimensional ℝ (Z₁ i)]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (ρ : ∀ i, X → Z₁ i)
    (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (U i)) (hsub : ∀ i x, x ∈ U i →
      Function.Surjective (fderiv ℝ (ρ i) x)) (m : ι → ℕ)
    (hcone : ∀ i (t : ℝ), t ≠ 0 → ∀ x, t • x ∈ U i ↔ x ∈ U i)
    (hscale : ∀ i (t : ℝ), t ≠ 0 → ∀ x ∈ U i, ρ i (t • x) = t^(m i) • ρ i x)
    (O : Set ((Fin k → ℝ) →L[ℝ] X)) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ T ∈ O, ∀ i (w : Fin k → ℝ), w ≠ 0 → T w ∈ U i → ρ i (T w) = 0 →
      Function.Surjective ((fderiv ℝ (ρ i) (T w)).comp T) := by
  let κ := linearFrameCoordinates (Fin k → ℝ) X
  have hgood := ae_linearFrame_transverse_conic_charts (k := k) Z₁ U hU ρ hρ hsub m hcone hscale
  have hpos := (hO.preimage κ.continuous).measure_pos volume (hne.preimage κ.surjective)
  obtain ⟨θ,hθ,ht⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' (ae_restrict_of_ae hgood)
  exact ⟨κ θ,hθ,ht⟩

end Projective
end CriticalEmbedding.SignedPencils.P03
