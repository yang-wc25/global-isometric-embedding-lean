import CriticalEmbedding.Convergence.PhysicalStressComparison

/-! # Complete normalized shape rows on the actual smoothed comparison

The low position norm buys three native derivatives of the smoothed
displacement. The transported row difference pays for both the Hessian
of that displacement and the change of the normal frame. All unit
combinations of the original rows use the same small radius. -/

noncomputable section

open Set Filter Metric Manifold IsManifold Bundle GlobalEmbedding.Paper
open scoped Topology ContDiff BigOperators InnerProductSpace

namespace CriticalEmbedding.Coefficients.ReachedShape

open Convergence Convergence.Smoothing Correction.Phase1 Installation
  Installation.FirstJetClass Installation.PolarGap NewBatch09

variable {n q : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev shapeJetDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] shapeJetDualSeminorm

private abbrev shapeJetFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev shapeJetFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] shapeJetFormNorm shapeJetFormSeminorm

private abbrev shapeJetFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] shapeJetFormSpace

/-- The complete normalized row difference at a fixed normal input. -/
def rowDifference (μ : ℝ) (f fbar : X → Y) (ν N : Fin q → X → Y)
    (t : E q) (y : X) : Form :=
  normalRowSynthesis μ fbar N y t - normalRowSynthesis μ f ν y t

private theorem difference_is_actual (μ : ℝ) (f u : X → Y) (ν : Fin q → X → Y)
    (O : Set X) (normal : ∀ i y, y∈O → ν i y∈firstJetNormal (fderiv ℝ f y)) (t : E q) :
    let N := fun i => ShapeResponse.transportedColumn f u μ (ν i)
    EqOn (rowDifference μ f (f+μ • u) ν N t)
      (ShapeOperator.actualRow Finset.univ f u μ ν (fun i _ => t i)) O := by
  intro N
  have newNormal (i : Fin q) (z : X) :
      N i z ∈ firstJetNormal (fderiv ℝ (f+μ • u) z) := by
    change GlobalEmbedding.NormalPolar.actualPolarOperator _ _ (ν i z) ∈ _
    rw [GlobalEmbedding.NormalPolar.actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  intro y hy
  have entry (i : Fin q) (a b : X) :
      ShapeResponse.dividedEntry f u μ (ν i) a b y =
        normalizedNormalShapeRow μ (f+μ • u) (N i) y a b - normalizedNormalShapeRow μ f (ν i) y a b := by
    have row₁ := normalizedNormalShapeRow_eqOn_hessian μ f (ν i) (fun z hz => normal i z hz) hy
    have row₂ := normalizedNormalShapeRow_eqOn_hessian μ (f+μ • u) (N i) (fun z _ => newNormal i z) hy
    rw [row₁,row₂]
    change μ⁻¹ * (inner ℝ (N i y) (ShapeResponse.rawHessian (f+μ • u) y a b) -
      inner ℝ (ν i y) (ShapeResponse.rawHessian f y a b)) = _
    exact mul_sub _ _ _
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  change normalRowSynthesis μ (f+μ • u) N y t a b - normalRowSynthesis μ f ν y t a b = _
  rw [ShapeOperator.actualRow_apply,normalRowSynthesis_apply,normalRowSynthesis_apply]
  simp only [_root_.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [entry i a b,mul_sub]

/-- The same fixed finite family controls every unit linear combination
of its normalized rows, with both tangent slots retained. -/
theorem normalized_rows_first_price (q : ℕ) (B a R : ℝ) (ha : 0<a) :
    ∃ K>0, ∀ (f u : X → Y) (O : Set X), IsOpen O →
      ContDiffOn ℝ 3 f O → ContDiffOn ℝ 3 u O →
      ∀ (μ δ : ℝ), 0<μ → μ≤1 → 0≤δ → δ≤1 → δ≤a/6 →
      ∀ (ν : Fin q → X → Y),
        (∀ i y,y∈O → DifferentiableAt ℝ (ν i) y ∧ ν i y∈firstJetNormal (fderiv ℝ f y) ∧
          ‖ν i y‖≤R ∧ ‖fderiv ℝ (ν i) y‖≤R) →
        ∀ y∈O, fderiv ℝ f y ∈ firstJets B a →
        ‖iteratedFDeriv ℝ 2 f y‖≤R → ‖iteratedFDeriv ℝ 3 f y‖≤R →
        (∀ j : ℕ, 1≤j → j≤3 → ‖iteratedFDeriv ℝ j u y‖≤δ) →
        ∀ t : E q, ‖t‖≤1 →
          let e := rowDifference μ f (f+μ • u) ν (fun i => ShapeResponse.transportedColumn f u μ (ν i)) t
          DifferentiableAt ℝ e y ∧ ‖e y‖≤K*δ ∧ ‖fderiv ℝ e y‖≤K*δ := by
  let R' := max R 1
  have hR : R≤R' := le_max_left _ _
  have one : 1≤R' := le_max_right _ _
  obtain ⟨K,hK,price⟩ := ShapeOperator.exists_uniform_actualRow_operator_bound
    (E := X) (F := Y) (Finset.univ : Finset (Fin q)) B a R' ha (zero_le_one.trans one)
  refine ⟨K,hK,?_⟩
  intro f u O opened hf hu μ δ hμ hμ1 hδ hδ1 small ν columns y hy hfirst h2 h3 jets t norm e
  let coeff := fun (i : Fin q) (_ : X) => t i
  have near (i : Fin q) : ∀ᶠ z in 𝓝 y,ν i z∈firstJetNormal (fderiv ℝ f z) := by
    filter_upwards [opened.mem_nhds hy] with z hz
    exact (columns i z hz).2.1
  have scalar (i : Fin q) : ‖fderiv ℝ (coeff i) y‖≤R' := by
    have eq : fderiv ℝ (coeff i) y = 0 := (hasFDerivAt_const (𝕜 := ℝ) (t i : ℝ) y).fderiv
    rw [eq,norm_zero]
    exact zero_le_one.trans one
  have p := price f u O opened hf hu y hy hfirst μ δ hμ hμ1 hδ hδ1 small
    ((ShapeResponse.raw_jet_norms f y).1.le.trans (h2.trans hR))
    ((ShapeResponse.raw_jet_norms f y).2.le.trans (h3.trans hR))
    (by simpa only [norm_iteratedFDeriv_one] using jets 1 le_rfl (by decide))
    ((ShapeResponse.raw_jet_norms u y).1.le.trans (jets 2 (by decide) (by decide)))
    ((ShapeResponse.raw_jet_norms u y).2.le.trans (jets 3 (by decide) le_rfl))
    ν coeff (fun i _ => ⟨(columns i y hy).1,differentiableAt_const _,near i,
      (columns i y hy).2.2.1.trans hR,(columns i y hy).2.2.2.trans hR,
      (PiLp.norm_apply_le t i).trans (norm.trans one),scalar i⟩)
  have eq : e =ᶠ[𝓝 y] ShapeOperator.actualRow Finset.univ f u μ ν coeff :=
    (difference_is_actual μ f u ν O (fun i z hz => (columns i z hz).2.1) t).eventuallyEq_of_mem
      (opened.mem_nhds hy)
  refine ⟨p.1.congr_of_eventuallyEq eq,?_,?_⟩
  · rw [eq.eq_of_nhds]; exact p.2.1
  · rw [eq.fderiv_eq]; exact p.2.2.1

variable {ι M : Type*} [Fintype ι] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

private theorem physical_chart_update (e : OpenPartialHomeomorph M X) (c : X)
    (s : {r : ℝ // 0<r}) (F W : M → Y) (μ : ℝ) :
    let z := W ∘ ((nativeChart e c s).symm : X → M)
    nativePosition (installedPosition F W ((s:ℝ)*μ) ∘ (e.symm : X → M)) c s =
      nativePosition (F ∘ (e.symm : X → M)) c s + μ • (z-fun _ => z 0) := by
  intro z
  funext y
  change (s:ℝ)⁻¹ • ((F (e.symm (c+(s:ℝ) • y)) + ((s:ℝ)*μ) • W (e.symm (c+(s:ℝ) • y))) -
    (F (e.symm c)+((s:ℝ)*μ) • W (e.symm c))) =
    (s:ℝ)⁻¹ • (F (e.symm (c+(s:ℝ) • y))-F (e.symm c)) +
      μ • (W (e.symm (c+(s:ℝ) • y))-W (e.symm (c+(s:ℝ) • (0:X))))
  rw [smul_zero,add_zero,add_sub_add_comm,smul_add,←smul_sub,smul_smul,←mul_assoc,
    inv_mul_cancel₀ s.property.ne',one_mul]

/-- One original low-position threshold controls all charts of the coupled
comparison, every smoothing order and both shape and spatial derivative
on the same original open subsets. -/
theorem smoothed_native_shape_jet_window (g : Reference.Draft.Metric n M) (A : BufferedScalarAtlas ι n M)
    (q : ℕ) (R η : ℝ) (positive : 0<η) :
    ∃ ρ>0, ρ≤1 ∧ ∀ (c : ι → X) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
      ∀ (μ : ℝ), 0<μ → μ≤1 → ∀ (F W : M → Y) (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W),
      (∀ x v, |originalResidual g F x v v|≤(1/2:ℝ)*g.inner x v v) →
      ‖A.lowPosition c s W hW‖≤ρ → ∀ (m : ℕ) (b : ℝ), 0<b → 2*b≤A.radius →
      ∀ D : SymmetricTensorSection (I := IM) (M := M),
      let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff W D
      let Fbar := installedPosition F pair.1 ((s:ℝ)*μ)
      ∀ (i : ι) (O : Set X), IsOpen O → O⊆A.observationSet c s i →
      let d := A.chart i
      let f := nativePosition (F ∘ (d.symm : X → M)) (c i) s
      let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) (c i) s
      (∀ y∈O,‖iteratedFDeriv ℝ 2 f y‖≤R ∧ ‖iteratedFDeriv ℝ 3 f y‖≤R) →
      ∀ ν : Fin q → X → Y,
        (∀ j y,y∈O → DifferentiableAt ℝ (ν j) y ∧ ν j y∈firstJetNormal (fderiv ℝ f y) ∧
          ‖ν j y‖≤R ∧ ‖fderiv ℝ (ν j) y‖≤R) →
        let N := comparisonNormalColumns d (c i) s μ F Fbar ν
        ∀ t : E q,‖t‖≤1 → ∀ y∈O,
          let err := rowDifference μ f fbar ν N t
          DifferentiableAt ℝ err y ∧ ‖err y‖<η ∧ ‖fderiv ℝ err y‖<η := by
  obtain ⟨B,_,a,ha,ell⟩ := NativeEllipticity.exists_finite_native_firstJetClass g A.chart A.smoothChart
    (fun i => tsupport (A.cutoff i)) A.compactCutoff A.supportCutoff
  obtain ⟨K,hK,price⟩ := normalized_rows_first_price (n := n) q B a R ha
  let δ := min 1 (min (a/6) (η/(2*(K+1))))
  have hδ : 0<δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδa : δ≤a/6 := (min_le_right _ _).trans (min_le_left _ _)
  have cost : K*δ<η := by
    have bound : δ≤η/(2*(K+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have mul := (le_div_iff₀ (by positivity : 0<2*(K+1))).mp bound
    nlinarith only [mul,hK,hδ,mul_nonneg hK.le hδ.le]
  obtain ⟨ρ,hρ,hρ1,low⟩ := A.exists_common_lowPosition_radius (F := Y) hδ
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro c s hs μ hμ hμ1 F W hF hW residual paid m b hb buffer D pair Fbar i O opened inside
    d f fbar hjet ν columns N t ht y hy err
  let Wbar := A.smoothMap c s m b W
  have ws := A.smoothMap_contMDiff c s m b hW
  have hpair : pair.1=Wbar := (A.smoothMap_eq_physical c s m hb W).symm
  have small := (low c s hs m b hb buffer W hW paid).2.le
  let ob := nativeChart d (c i) s
  let z := Wbar ∘ (ob.symm : X → M)
  let u := z-fun _ : X => z 0
  have update : fbar=f+μ • u := by
    change nativePosition (installedPosition F pair.1 ((s:ℝ)*μ) ∘ (d.symm : X → M)) (c i) s = _
    rw [hpair]
    exact physical_chart_update d (c i) s F Wbar μ
  have divUpdate : μ⁻¹ • (fbar-f) = u := by
    rw [update]
    funext x
    change μ⁻¹ • ((f x + μ • u x)-f x) = u x
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hμ.ne',one_smul]
  have normalId : N = fun j => ShapeResponse.transportedColumn f u μ (ν j) := by
    change (fun j => ShapeResponse.transportedColumn f (μ⁻¹ • (fbar-f)) μ (ν j))=_
    rw [divUpdate]
  have htarget (x : X) (hx : x∈O) : x∈ob.target :=
    nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s (inside hx)
  have maxAt := nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s
  have reg (P : M → Y) (hp : ContMDiff IM IY ∞ P) (x : X) (hx : x∈O) :
      ContDiffAt ℝ ∞ (P ∘ (ob.symm : X → M)) x :=
    ((hp (ob.symm x)).comp x (contMDiffAt_symm_of_mem_maximalAtlas maxAt (htarget x hx))).contDiffAt
  have hf : ContDiffOn ℝ 3 f O := by
    intro x hx
    change ContDiffWithinAt ℝ 3 (fun v => (s:ℝ)⁻¹ •
      ((F ∘ (ob.symm : X → M)) v - F (d.symm (c i)))) O x
    exact (((reg F hF x hx).sub contDiffAt_const).const_smul ((s:ℝ)⁻¹)).contDiffWithinAt.of_le (by simp)
  have hu : ContDiffOn ℝ 3 u O := fun x hx =>
    ((reg Wbar ws x hx).sub contDiffAt_const).contDiffWithinAt.of_le (by simp)
  have jets (j : ℕ) (hj : 1≤j) (hj3 : j≤3) : ‖iteratedFDeriv ℝ j u y‖≤δ := by
    have diff : ContDiffAt ℝ j z y := (reg Wbar ws y hy).of_le (by simp)
    change ‖iteratedFDeriv ℝ j (z-fun _ : X => z 0) y‖≤δ
    rw [iteratedFDeriv_sub_apply diff contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : j≠0) (z 0),Pi.zero_apply,sub_zero]
    exact (A.lowPosition_norm_le_iff c s Wbar ws hδ.le).mp small i j hj3 y (inside hy)
  have obs := inside hy
  have phys : c i + (s:ℝ) • y∈tsupport (A.cutoff i) := by
    change y∈tsupport (nativeOuterCutoff (A.cutoff i) (c i) s) at obs
    rwa [nativeOuterCutoff_tsupport] at obs
  have bounds := price f u O opened hf hu μ δ hμ hμ1 hδ.le (min_le_left _ _) hδa ν columns y hy
    (ell F hF residual i (c i) s y phys) (hjet y hy).1 (hjet y hy).2 jets t ht
  have eq : err = rowDifference μ f (f+μ • u) ν (fun j => ShapeResponse.transportedColumn f u μ (ν j)) t := by
    dsimp only [err]
    rw [normalId,update]
  rw [eq]
  exact ⟨bounds.1,bounds.2.1.trans_lt cost,bounds.2.2.trans_lt cost⟩

#print axioms smoothed_native_shape_jet_window
end CriticalEmbedding.Coefficients.ReachedShape
