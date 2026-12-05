import CriticalEmbedding.Installation.NativePhysicalShapePolar
import CriticalEmbedding.Installation.NativeShapeTransform

/-! The physical representative of a native update, including its
centering constant. A chart germ suffices to read the actual second
fundamental form of a given smooth manifold map. -/
noncomputable section
open Bundle Filter Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped Topology ContDiff
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.NativeShapeJetIdentity

namespace CriticalEmbedding.Installation.NativeShapePhysicalization
variable {n N : ℕ}
local notation "D" => E n
local notation "V" => E N
local notation "Hess" => D →L[ℝ] D →L[ℝ] V

def physicalUpdate (F Z : D → V) (c : D) (s : {t : ℝ // 0<t}) (μ : ℝ) (z : D) : V :=
  F z + ((s:ℝ)*μ) • Z ((s:ℝ)⁻¹ • (z-c))

/-- The native chart centers the updated physical graph at its own
value at c, including the possible nonzero displacement at the center. -/
theorem recenter_physicalUpdate (F Z : D → V) (c : D) (s : {t : ℝ // 0<t}) (μ : ℝ) (y : D) :
    nativePosition (physicalUpdate F Z c s μ) c s y =
      (nativePosition F c s+μ • Z) y - μ • Z 0 := by
  simp only [nativePosition,physicalUpdate,add_sub_cancel_left,sub_self,smul_zero,smul_smul,
    inv_mul_cancel₀ s.property.ne',one_smul,Pi.add_apply,Pi.smul_apply,smul_sub,smul_add]
  rw [show (s:ℝ)⁻¹*((s:ℝ)*μ) = μ by field_simp [s.property.ne']]
  abel

private theorem jets_of_add_constant {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f g : X → Y) (x : X) (b : Y)
    (h : f =ᶠ[𝓝 x] fun z => g z+b) : fderiv ℝ f x=fderiv ℝ g x ∧
    fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := by
  have eq : fderiv ℝ (fun z => g z+b) = fderiv ℝ g := funext (fun _ => fderiv_add_const _)
  have hd := h.fderiv (𝕜:=ℝ)
  rw [eq] at hd
  exact ⟨hd.eq_of_nhds,hd.fderiv_eq⟩

/-- The chart germ at the observation point suffices for both derivatives.
There is no requirement that the same germ cover the chart center. -/
theorem native_shape_germ (G F Z : D → V) (c : D) (s : {t : ℝ // 0<t}) (μ : ℝ) (y : D)
    (hg : G =ᶠ[𝓝 (c+(s:ℝ) • y)] physicalUpdate F Z c s μ) :
    let Q := nativePosition F c s+μ • Z
    fderiv ℝ (nativePosition G c s) y = fderiv ℝ Q y ∧
      fderiv ℝ (fderiv ℝ (nativePosition G c s)) y = fderiv ℝ (fderiv ℝ Q) y := by
  intro Q
  let f := physicalUpdate F Z c s μ
  let point := fun z : D => c+(s:ℝ) • z
  let b := (s:ℝ)⁻¹ • (f c-G c)-μ • Z 0
  have hpoint : ContinuousAt point y := (continuous_const.add (continuous_id.const_smul (s:ℝ))).continuousAt
  have hp : (fun z => G (point z)) =ᶠ[𝓝 y] fun z => f (point z) := hg.comp_tendsto hpoint
  have hnear : nativePosition G c s =ᶠ[𝓝 y] fun z => Q z + b := by
    filter_upwards [hp] with z hz
    calc
      _ = nativePosition f c s z+(s:ℝ)⁻¹ • (f c-G c) := by
        change (s:ℝ)⁻¹ • (G (point z)-G c) = (s:ℝ)⁻¹ • (f (point z)-f c)+(s:ℝ)⁻¹ • (f c-G c)
        rw [hz,←smul_add]
        congr 1
        abel
      _ = _ := by
        have hr := recenter_physicalUpdate F Z c s μ z
        change nativePosition f c s z = Q z-μ • Z 0 at hr
        rw [hr]
        dsimp only [b]
        abel
  exact jets_of_add_constant (nativePosition G c s) Q y b hnear

variable {M : Type*} [TopologicalSpace M]

/-- Actual normalized post-update shape in an actual manifold chart.
The smooth map g is a separate input whose coordinate representative
agrees with the displayed constructed update on a neighborhood of e x. -/
theorem shapeError_trueSecondForm [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ,E n) M] (g : M → E N) (hg : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,V) ∞ g)
    (e : OpenPartialHomeomorph M D) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,D) ∞ M) (x : M) (hx : x∈e.source)
    (F Z : D → V) (c : D) (s : {t : ℝ // 0<t}) (L : ℝ) (hL : 0<L) (y : D) (hy : c+(s:ℝ) • y=e x)
    (hm : g ∘ (e.symm : D → M) =ᶠ[𝓝 (e x)] physicalUpdate F Z c s (L*(s:ℝ)))
    (row : D → Hess) (v w : TangentSpace 𝓘(ℝ,D) x) :
    let u := mvfderiv 𝓘(ℝ,D) (e : M → D) x v
    let u' := mvfderiv 𝓘(ℝ,D) (e : M → D) x w
    let P := nativePosition F c s
    let Q := P+(L*(s:ℝ)) • Z
    let U := actualPolarOperator (firstJetNormal (fderiv ℝ Q y)).starProjection (firstJetNormal (fderiv ℝ P y)).starProjection
    shapeError F Z c s L row y u u' = L⁻¹ •
      (trueSecondForm g hg x (symmetricSquareProduct (TangentSpace 𝓘(ℝ,D) x) v w) : V) - U (row y u u') := by
  intro u u' P Q U
  have jet := native_shape_germ (g ∘ (e.symm : D → M)) F Z c s (L*(s:ℝ)) y (hy ▸ hm)
  have h := nativeProjectedHessian_chart_tangents g hg e he x hx c s y hy v w
  unfold nativeProjectedHessian at h
  have hn := congrArg (fun A : D →L[ℝ] V => (firstJetNormal A).starProjection) jet.1
  rw [hn,jet.2] at h
  change (L*(s:ℝ))⁻¹ • (firstJetNormal (fderiv ℝ Q y)).starProjection (fderiv ℝ (fderiv ℝ Q) y u u') - U (row y u u') = _
  rw [h,smul_smul,show (L*(s:ℝ))⁻¹*(s:ℝ)=L⁻¹ by field_simp [s.property.ne']]

end CriticalEmbedding.Installation.NativeShapePhysicalization
