import CriticalEmbedding.SignedPencils.P03.OrderedSchurFrameAtlas
import CriticalEmbedding.SignedPencils.P03.SchurMarkedDimension

/-! # Recovery of Schur direction fibers in the original marked parameters

The matching equation identifies the frame read from the raw parameters
with the frame of an actual joint incidence chart. Its derivative is
onto in the raw variables. Projecting its zero chart retains both the
raw parameter and all directions, so recovery of the direction fibers
is simultaneous over every mark.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module MeasureTheory SignedPencilScratch
open scoped ContDiff

section Matching

variable {k n a : ℕ} {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Match one smooth incidence chart to the true parameter readout.
The exact lost dimension is the full dimension of the output frame. -/
theorem marked_matching_direction_charts
    (D : Set (RealChartSpace k × RealChartSpace n)) (hD : IsOpen D)
    (F : RealChartSpace k × RealChartSpace n → A) (hF : ContDiffOn ℝ ∞ F D)
    (hsub : ∀ z ∈ D, Function.Surjective ((fderiv ℝ F z).comp
      (ContinuousLinearMap.inl ℝ (RealChartSpace k) (RealChartSpace n))))
    (U : Set (RealChartSpace a)) (hU : IsOpen U) (γ : RealChartSpace a → A × Y)
    (hγ : ContDiffOn ℝ ∞ γ U) :
    ∃ (I : Type) (_ : Countable I) (m : I → ℕ) (O : ∀ i, Set (RealChartSpace (m i)))
      (g : ∀ i, RealChartSpace (m i) → RealChartSpace k × Y),
      (∀ i, IsOpen (O i) ∧ ContDiffOn ℝ ∞ (g i) (O i) ∧
        m i + finrank ℝ A ≤ k+n+a) ∧
      ∀ z ∈ D, ∀ t ∈ U, F z = (γ t).1 → (z.1,(γ t).2) ∈ ⋃ i, g i '' O i := by
  let E := (RealChartSpace k × RealChartSpace n) × RealChartSpace a
  let domain : Set E := D ×ˢ U
  let f : E → A := fun w => F w.1 - (γ w.2).1
  let project : E → RealChartSpace k × Y := fun w => (w.1.1,(γ w.2).2)
  let B := domain ∩ f ⁻¹' {0}
  have hd : IsOpen domain := hD.prod hU
  have hf : ContDiffOn ℝ ∞ f domain :=
    (hF.comp contDiff_fst.contDiffOn (fun _ h => h.1)).sub
      (hγ.fst.comp contDiff_snd.contDiffOn (fun _ h => h.2))
  have hproject : ContDiffOn ℝ ∞ project domain :=
    (contDiff_fst.comp contDiff_fst).contDiffOn.prodMk
      (hγ.snd.comp contDiff_snd.contDiffOn (fun _ h => h.2))
  have hr (w : E) (hw : w ∈ B) : finrank ℝ A ≤ finrank ℝ (fderiv ℝ f w).range := by
    have hF' := ((hF.contDiffAt (hD.mem_nhds hw.1.1)).differentiableAt (by simp)).hasFDerivAt
    have hγ' := ((hγ.fst.contDiffAt (hU.mem_nhds hw.1.2)).differentiableAt (by simp)).hasFDerivAt
    let l := ContinuousLinearMap.fst ℝ (RealChartSpace k × RealChartSpace n) (RealChartSpace a)
    let r := ContinuousLinearMap.snd ℝ (RealChartSpace k × RealChartSpace n) (RealChartSpace a)
    have he := (hF'.comp w l.hasFDerivAt).sub (hγ'.comp w r.hasFDerivAt)
    have honto : Function.Surjective (fderiv ℝ f w) := by
      intro y
      obtain ⟨v,hv⟩ := hsub w.1 hw.1.1 y
      refine ⟨((v,0),0),?_⟩
      rw [show fderiv ℝ f w = _ from he.fderiv]
      change fderiv ℝ F w.1 (v,0) - fderiv ℝ (fun t => (γ t).1) w.2 0 = y
      rw [map_zero,sub_zero]
      exact hv
    rw [LinearMap.range_eq_top.mpr honto,finrank_top]
  obtain ⟨I,m,O,g,hI,hg,hcover⟩ := projected_zero_set_rank_countable_charts domain hd f hf B
    (fun _ h => h) (finrank ℝ A) hr project hproject
  have hdim : finrank ℝ E = k+n+a := by simp [E,RealChartSpace,Module.finrank_prod]
  refine ⟨I,hI.to_subtype,m,O,g,fun i => ⟨(hg i).1,(hg i).2.1,hdim ▸ (hg i).2.2⟩,?_⟩
  intro z hz t ht he
  exact hcover ⟨(z,t),⟨⟨hz,ht⟩,sub_eq_zero.mpr he⟩,rfl⟩

end Matching

section Material

variable {X K : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
private local instance markedSchurFiberWAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable {G r J k n d : ℕ}
  (hsym : ∀ q : W, ∀ x y : X, (q : LinearMap.BilinForm ℝ X) x y = (q : LinearMap.BilinForm ℝ X) y x)
  (hW : finrank ℝ W = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)
  (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (schurDoubleStressKernel W v w) ≤ J)
  (D : Set (RealChartSpace k × RealChartSpace n)) (hD : IsOpen D)
  (F : RealChartSpace k × RealChartSpace n → CubicKernelCoordinates (K →ₗ[ℝ] W))
  (hF : ContDiffOn ℝ ∞ F D)
  (hsub : ∀ z ∈ D, Function.Surjective ((fderiv ℝ F z).comp
    (ContinuousLinearMap.inl ℝ (RealChartSpace k) (RealChartSpace n))))

include hsym hW hn hdouble hD hF hsub in
/-- At almost every raw parameter all marks are handled simultaneously.
The tuple of immersed directions may be selected after choosing the raw
parameter and the mark. In fact one direction tuple works for all
marks of that parameter. -/
theorem ae_markedSchurFailure_avoids_immersed
    (hcost : G*finrank ℝ X+n < G*d+G*(finrank ℝ P-(J+G*r+1))) :
    ∀ᵐ q : RealChartSpace k, ∀ (V : Set (Fin G → RealChartSpace d))
      (φ : (Fin G → RealChartSpace d) → (Fin G → CubicKernelCoordinates X)) (z : Fin G → RealChartSpace d),
      IsOpen V → z ∈ V → ContDiffAt ℝ ∞ φ z → Function.Injective (fderiv ℝ φ z) →
      ∃ y ∈ V, ∀ b : RealChartSpace n, (q,b) ∈ D →
        ¬ orderedSchurFailureTuple W P r ((cubicKernelCoordinatesEquiv _).symm (F (q,b)))
          (fun i => (cubicKernelCoordinatesEquiv X).symm (φ y i)) := by
  classical
  obtain ⟨I,hI,m,U,γ,hγ,hcover⟩ :=
    orderedSchurFailure_global_charts (K := K) (G := G) (r := r) W P hsym hW hn J hdouble
  letI : Countable I := hI
  choose T hT a O g hg hgcover using fun i : I =>
    marked_matching_direction_charts D hD F hF hsub (U i) (hγ i).1 (γ i) (hγ i).2.1
  letI (i : I) : Countable (T i) := hT i
  let idx := (i : I) × T i
  let dim := fun i : idx => a i.1 i.2
  let patches := fun i : idx => O i.1 i.2
  let param := fun (i : idx) t => (g i.1 i.2 t).1
  let axes := fun (i : idx) t => (g i.1 i.2 t).2
  have hdim (i : idx) : dim i < k+G*d := by
    have h₁ := (hγ i.1).2.2
    have h₂ := (hg i.1 i.2).2.2
    have hh := (cubicKernelCoordinatesEquiv (K →ₗ[ℝ] W)).finrank_eq
    rw [← hh] at h₂
    change a i.1 i.2 < _
    omega
  have h := ae_directionTupleFiberRegular dim patches param axes hdim
    (fun i => (hg i.1 i.2).2.1.fst.differentiableOn (by simp))
    (fun i => (hg i.1 i.2).2.1.snd.differentiableOn (by simp))
  filter_upwards [h] with q hq
  intro V φ z hV hz hφ hi
  obtain ⟨y,hy,hmiss⟩ := hq V φ z hV hz hφ hi
  refine ⟨y,hy,?_⟩
  intro b hb bad
  have hx : (F (q,b),φ y) ∈ orderedSchurFailureSet (K := K) (G := G) (r := r) W P := bad
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx)
  obtain ⟨t,ht,he⟩ := hi
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hgcover i (q,b) hb t ht (congrArg Prod.fst he).symm)
  obtain ⟨s,hs,he'⟩ := hj
  exact hmiss ⟨i,j⟩ s hs (congrArg Prod.fst he') ((congrArg Prod.snd he').trans (congrArg Prod.snd he))

end Material

end CriticalEmbedding.SignedPencils.P03
