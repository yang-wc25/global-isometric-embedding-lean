import CriticalEmbedding.Convergence.PhysicalQuarticSourceEntrance
import CriticalEmbedding.Convergence.PhysicalMixedWeightAssembly

/-!
# Open solving domains around the actual terminal samples

The margin of an operator at a sample survives a small change of that
operator in norm. The three operators evaluated below come from the
installed first derivative, the actual normal row and the original kernel
chart. Their open neighborhood contains the samples and a uniform
thickening of the compact forcing support. All finite derivative prices
are still tested on the original samples.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Convergence
open Installation Installation.PolarGap Correction.Phase1 Correction.IntegerCarriers NewBatch09
open CriticalEmbedding.Phase1 Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000

section Buffer
variable {X U V U' V' : Type*} [PseudoMetricSpace X] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U'] [NormedSpace ℝ U']
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

private theorem terminal_operator_half {L A : U →L[ℝ] V} {α : ℝ}
    (paid : ∀ v, α*‖v‖ ≤ ‖L v‖) (hnear : ‖L-A‖ ≤ α/2) (v : U) :
    (α/2)*‖v‖ ≤ ‖A v‖ := by
  have gap := ((L-A).le_opNorm v).trans (mul_le_mul_of_nonneg_right hnear (norm_nonneg _))
  have triangle := norm_add_le ((L-A) v) (A v)
  rw [ContinuousLinearMap.sub_apply] at gap
  rw [ContinuousLinearMap.sub_apply,sub_add_cancel] at triangle
  linarith only [paid v,gap,triangle]

/-- Both linear floors and the scalar minor are purchased only on Z. Every
sample survives in the open set, including samples outside the compact body. -/
theorem exists_terminal_operator_buffer {O Z K : Set X} (openO : IsOpen O) (sample : Z ⊆ O)
    (compact : IsCompact K) (body : K ⊆ Z) (L : X → U →L[ℝ] V) (B : X → U' →L[ℝ] V')
    (det : X → ℝ) (lc : ContinuousOn L O) (bc : ContinuousOn B O) (dc : ContinuousOn det O)
    {g α Δ : ℝ} (hg : 0 < g) (ha : 0 < α) (hd : 0 < Δ)
    (gram : ∀ x ∈ Z, ∀ u, g*‖u‖ ≤ ‖L x u‖)
    (row : ∀ x ∈ Z, ∀ v, α*‖v‖ ≤ ‖B x v‖)
    (minor : ∀ x ∈ Z, Δ ≤ det x) :
    ∃ (Ω : Set X) (δ : ℝ), IsOpen Ω ∧ Z ⊆ Ω ∧ Ω ⊆ O ∧ 0 < δ ∧ thickening δ K ⊆ Ω ∧
      ∀ y ∈ Ω, (∀ u, (g/2)*‖u‖ ≤ ‖L y u‖) ∧ (∀ v, (α/2)*‖v‖ ≤ ‖B y v‖) ∧ Δ/2 ≤ det y := by
  let good : Set X := {y | y ∈ O ∧ (∀ u, (g/2)*‖u‖ ≤ ‖L y u‖) ∧
    (∀ v, (α/2)*‖v‖ ≤ ‖B y v‖) ∧ Δ/2 ≤ det y}
  have inside : Z ⊆ interior good := by
    intro x hx
    have nb := openO.mem_nhds (sample hx)
    have lnorm : ContinuousAt (fun y ↦ ‖L x-L y‖) x :=
      (continuousAt_const.sub (lc.continuousAt nb)).norm
    have bnorm : ContinuousAt (fun y ↦ ‖B x-B y‖) x :=
      (continuousAt_const.sub (bc.continuousAt nb)).norm
    have lg := lnorm.tendsto.eventually_lt_const (show ‖L x-L x‖ < g/2 by simpa only [sub_self,norm_zero] using half_pos hg)
    have bg := bnorm.tendsto.eventually_lt_const (show ‖B x-B x‖ < α/2 by simpa only [sub_self,norm_zero] using half_pos ha)
    have dg := (dc.continuousAt nb).tendsto.eventually_const_lt ((half_lt_self hd).trans_le (minor x hx))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [nb,lg,bg,dg] with y hy hl hb hδ
    exact ⟨hy,terminal_operator_half (gram x hx) hl.le,terminal_operator_half (row x hx) hb.le,hδ.le⟩
  obtain ⟨δ,hδ,pad⟩ := compact.exists_thickening_subset_open isOpen_interior (body.trans inside)
  exact ⟨interior good,δ,isOpen_interior,inside,fun y hy ↦ (interior_subset hy).1,hδ,pad,
    fun y hy ↦ (interior_subset hy).2⟩

end Buffer

variable {n q : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Q" => E q
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ
set_option backward.isDefEq.respectTransparency false
private abbrev ptsbMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev ptsbMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev ptsbMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)
private abbrev ptsbMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
attribute [local instance 2300] ptsbMapNorm ptsbMapSeminorm ptsbMapSpace ptsbMapOpNorm
@[reducible] private local instance ptsbDualNorm : NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance ptsbDualSpace : NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance ptsbFormNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance ptsbFormSpace : NormedSpace ℝ Form := inferInstance
@[reducible] private local instance ptsbSynthNorm : NormedAddCommGroup (Q →L[ℝ] Form) := ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance ptsbSynthSpace : NormedSpace ℝ (Q →L[ℝ] Form) := inferInstance

/-- Normality of the displayed columns on an open domain removes the variable
normal projector from their bilinear readings. All three material fields
therefore give regularity before the rank buffer is chosen. -/
theorem terminalSource_components {O : Set X} (openO : IsOpen O) (μ : ℝ) (G : X → Y)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q)
    (rg : ContDiffOn ℝ ∞ G O) (rf : ContDiffOn ℝ ∞ frame O) (re : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x ∈ O, ∀ a, frame x (strength x a) ∈ firstJetNormal (fderiv ℝ G x)) :
    ∀ i, ContDiffOn ℝ ∞ (normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i)) O := by
  intro i
  apply contDiffOn_infty.mpr
  intro k
  exact contDiffOn_normalizedNormalShapeRow μ G _ openO k (rg.of_le (by simp))
    ((rf.clm_apply (re.clm_apply contDiffOn_const)).of_le (by simp)) (fun x hx ↦ normal x hx _)

private theorem terminalSource_synthesis_smooth {O : Set X} {μ : ℝ} {G : X → Y} {v : Fin q → X → Y}
    (cols : ∀ i, ContDiffOn ℝ ∞ (normalizedNormalShapeRow μ G (v i)) O) :
    ContDiffOn ℝ ∞ (normalRowSynthesis μ G v) O := by
  apply ContDiffOn.sum
  intro i _
  let e : Q →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin q) ℝ).toContinuousLinearMap
  exact (ContinuousLinearMap.smulRightL ℝ Q Form e).contDiff.comp_contDiffOn (cols i)

section Geometry
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- The first derivative, row conorm and determinant are read at the original
samples. The Riesz inverse uses their original conorm there. Halving the
determinant costs exactly a factor of two in its numerator coefficient. -/
theorem exists_buffered_physicalSourceRowGeometry (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (G : X → Y) (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q)
    {O Z K : Set X} (openO : IsOpen O) (sample : Z ⊆ O) (compact : IsCompact K) (body : K ⊆ Z)
    (rg : ContDiffOn ℝ ∞ G O) (rf : ContDiffOn ℝ ∞ frame O) (re : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x ∈ O, ∀ v, frame x (strength x v) ∈ firstJetNormal (fderiv ℝ G x))
    (det : X → ℝ) (dc : ContinuousOn det O) {cG α Δ ell G₀ R₀ F₀ E₀ : ℝ}
    (hg : 0 < cG) (ha : 0 < α) (hd : 0 < Δ) (N : ℕ)
    (gram : ∀ x ∈ Z, ∀ v : X, cG*‖v‖^2 ≤ ‖fderiv ℝ G x v‖^2)
    (floor : ∀ x ∈ Z, ∀ v : Q, α*‖v‖ ≤ ‖normalRowSynthesis μ G (physicalShapeColumns frame strength) x v‖)
    (minor : ∀ x ∈ Z, Δ ≤ det x)
    (pos : ∀ k ≤ N, ∀ x ∈ Z, ell^k*‖iteratedFDeriv ℝ (k+1) G x‖ ≤ G₀)
    (row : ∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, (∑ i : Fin q, ell^k*‖iteratedFDeriv ℝ k
      (normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i)) x‖) ≤ R₀*Δ)
    (ops : ∀ k ≤ N, ∀ x ∈ Z, ell^k*‖iteratedFDeriv ℝ k frame x‖ ≤ F₀ ∧
      ell^k*‖iteratedFDeriv ℝ k strength x‖ ≤ E₀) :
    ∃ (Ω : Set X) (δ : ℝ), IsOpen Ω ∧ Z ⊆ Ω ∧ Ω ⊆ O ∧ 0 < δ ∧ thickening δ K ⊆ Ω ∧
      (∀ x ∈ Ω, Δ/2 ≤ det x) ∧ PhysicalSourceRowGeometry j μ G frame strength Ω Z ell (Δ/2) N
        cG G₀ (2*R₀) (physicalShapeRieszPrice j/α) F₀ E₀ := by
  have cols := terminalSource_components openO μ G frame strength rg rf re normal
  have syn := terminalSource_synthesis_smooth cols
  have derivative := rg.fderiv_of_isOpen openO (m := ∞) (by simp)
  have floorDF (x : X) (hx : x ∈ Z) (v : X) : Real.sqrt cG*‖v‖ ≤ ‖fderiv ℝ G x v‖ := by
    have sq : (Real.sqrt cG*‖v‖)^2 ≤ ‖fderiv ℝ G x v‖^2 := by
      rw [mul_pow,Real.sq_sqrt hg.le]
      exact gram x hx v
    exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp sq
  obtain ⟨Ω,δ,openΩ,keep,inside,hdist,pad,margin⟩ := exists_terminal_operator_buffer openO sample compact body
    (fderiv ℝ G) (normalRowSynthesis μ G (physicalShapeColumns frame strength)) det derivative.continuousOn
    syn.continuousOn dc (Real.sqrt_pos.mpr hg) ha hd floorDF floor minor
  have onZ : PhysicalShapeRowSource μ α G frame strength Z :=
    ⟨ha,fun x hx ↦ rg.contDiffAt (openO.mem_nhds (sample hx)),floor⟩
  have onΩ : PhysicalShapeRowSource μ (α/2) G frame strength Ω :=
    ⟨half_pos ha,fun x hx ↦ rg.contDiffAt (openO.mem_nhds (inside hx)),fun x hx ↦ (margin x hx).2.1⟩
  refine ⟨Ω,δ,openΩ,keep,inside,hdist,pad,fun x hx ↦ (margin x hx).2.2,rg.mono inside,?_,gram,pos,
    physicalMaterialShapeRow_smooth j μ G frame strength (fun i ↦ (cols i).mono inside),onΩ.material_onto j,
    fun x hx ↦ physicalMaterialShapeRow_read j μ G frame strength (onΩ.regular x hx),
    fun x hx ↦ normal x (inside hx),fun i ↦ (cols i).mono inside,?_,rf.mono inside,re.mono inside,
    fun x hx ↦ (onZ.riesz_inverse hx (physicalMaterialShapeRow_read j μ G frame strength (onZ.regular x hx))).2.2,ops⟩
  · intro x hx a b eq
    have margin₁ := (margin x hx).1 (a-b)
    rw [map_sub,eq,sub_self,norm_zero] at margin₁
    by_contra ne
    exact (not_lt_of_ge margin₁) (mul_pos (half_pos (Real.sqrt_pos.mpr hg)) (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  · intro k h1 hk x hx
    exact (row k h1 hk x hx).trans_eq (by ring)

end Geometry

section WordSection
variable {κ «ι» J S F M : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "Word" => MixedIntegerWord κ «ι» S F n q

/-- The only changes to a word are the solving domain and the determinant
floor. Its measurements, carrier, chart, forcing rows and outer support
are definitionally the original ones. -/
def MixedIntegerWord.buffered («D» : Word) (Ω : Set X) : Word :=
  {«D» with domain := Ω, determinant := «D».determinant/2}

/-- The exact original support used by the count is preserved when restricting
to a buffer containing every point where either forcing slot is active. -/
theorem MixedIntegerWord.buffered_body («D» : Word) {Ω : Set X} (inside : Ω ⊆ «D».domain)
    (keep : «D».outerBody ⊆ Ω)
    (off : ∀ y ∈ «D».domain, y ∉ «D».outerBody → «D».forcing.1 y = 0 ∧ «D».forcing.2 y = 0) :
    («D».buffered Ω).body = «D».body := by
  apply congrArg closure
  ext y
  change (y ∈ Ω ∧ («D».forcing.1 y ≠ 0 ∨ «D».forcing.2 y ≠ 0)) ↔
    y ∈ «D».domain ∧ («D».forcing.1 y ≠ 0 ∨ «D».forcing.2 y ≠ 0)
  refine ⟨fun h ↦ ⟨inside h.1,h.2⟩,?_⟩
  rintro ⟨hy,active⟩
  refine ⟨keep ?_,active⟩
  by_contra out
  have zero := off y hy out
  exact active.elim (fun ne ↦ ne zero.1) (fun ne ↦ ne zero.2)

def MixedIntegerWord.kernelDet («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F) (w : ℝ) (y : X) : ℝ :=
  |Matrix.det (fun i l ↦ coordinatePencilOperator j («D».xi w y) (ContinuousLinearMap.id ℝ S)
    (β l) («D».kernel.inclusion y (u i)))|

/-- Continuity uses the elected kernel chart, the derivative of each original
phase and the actual integer coefficients in the fixed carrier. -/
theorem MixedIntegerWord.continuousOn_kernelDet («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F) (w : ℝ)
    {O : Set X} (openO : IsOpen O) (inside : O ⊆ «D».kernel.domain)
    (phase : ∀ l ∈ «D».label.support, ContDiffOn ℝ ∞ («D».phase l) O) :
    ContinuousOn («D».kernelDet j β u w) O := by
  have freq : ContDiffOn ℝ ∞ («D».xi w) O := by
    apply ContDiffOn.sum
    intro l hl
    exact ((phase l hl).fderiv_of_isOpen openO (m := ∞) (by simp)).const_smul _
  have pencil : ContDiff ℝ ∞ (fun t : StrongDual ℝ X ↦ coordinatePencilOperator j t (ContinuousLinearMap.id ℝ S)) := by
    apply contDiff_clm_apply_iff.mpr
    intro b
    apply contDiff_clm_apply_iff.mpr
    intro v
    exact (ContinuousLinearMap.apply ℝ ℝ (contractionKernelCovectorEval (j v) b)).contDiff
  have inclusion := «D».kernel.smooth_inclusion.mono inside
  let matrix := fun y : X ↦ (fun i l ↦ coordinatePencilOperator j («D».xi w y) (ContinuousLinearMap.id ℝ S)
    (β l) («D».kernel.inclusion y (u i)) : Matrix J J ℝ)
  have reg (i l : J) : ContDiffOn ℝ ∞ (fun y ↦ matrix y i l) O :=
    ((pencil.comp_contDiffOn freq).clm_apply contDiffOn_const).clm_apply (inclusion.clm_apply contDiffOn_const)
  intro x hx
  have mx : ContinuousAt matrix x := continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun l ↦
    ((reg i l).continuousOn.continuousAt (openO.mem_nhds hx))
  have dc : Continuous (fun v : Matrix J J ℝ ↦ v.det) := continuous_id.matrix_det
  exact (dc.continuousAt.comp mx).abs.continuousWithinAt

/-- Source measurements for an original word on its compact samples. No
surjectivity or inverse bound is supplied on its open material domain. The
fixed Riesz inverse on the sample set is obtained from the actual shape
conorm there. -/
theorem MixedIntegerWord.exists_buffered_raw («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (e : OpenPartialHomeomorph M X) (Fᵣ : M → Y) (μ h : ℝ) (N : ℕ)
    (P₀ P₁ R₀ V F₀ E₀ cG G₀ α : ℝ) (hg : 0 < cG) (ha : 0 < α)
    (small : «D».determinant ≤ 1) (positive : 0 < «D».determinant) (height : 0 < «D».seed)
    (openO : IsOpen «D».domain) (sample : «D».samples ⊆ «D».domain) (inChart : «D».domain ⊆ e.target)
    (inKernel : «D».domain ⊆ «D».kernel.domain) (compact : IsCompact «D».outerBody) (body : «D».outerBody ⊆ «D».samples)
    (sameH : «D».H = fun _ ↦ (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv)
    (fast : ∀ l ∈ «D».label.support, h^«D».exponent ≤ «D».wavelength l) (mass : (∑ l ∈ «D».label.support, |(«D».label l : ℝ)|) ≤ 4)
    (phase : ∀ l ∈ «D».label.support, ContDiffOn ℝ ∞ («D».phase l) «D».domain)
    (first : ∀ x ∈ «D».samples, ∀ l ∈ «D».label.support, ‖fderiv ℝ («D».phase l) x‖ ≤ P₀) :
    let G := Fᵣ ∘ (e.symm : X → M)
    let ell := Real.sqrt (h^«D».exponent)
    «D».B = physicalMaterialShapeRow j μ G «D».frame «D».strength →
    ContDiffOn ℝ ∞ G «D».domain → ContDiffOn ℝ ∞ «D».frame «D».domain → ContDiffOn ℝ ∞ «D».strength «D».domain →
    (∀ x ∈ «D».domain, ∀ v, «D».frame x («D».strength x v) ∈ firstJetNormal (fderiv ℝ G x)) →
    (∀ x ∈ «D».samples, ∀ v : X, cG*‖v‖^2 ≤ ‖fderiv ℝ G x v‖^2) →
    (∀ x ∈ «D».samples, ∀ v : Q, α*‖v‖ ≤ ‖normalRowSynthesis μ G (physicalShapeColumns «D».frame «D».strength) x v‖) →
    (∀ x ∈ «D».samples, «D».determinant ≤ «D».kernelDet j β u (h^«D».exponent) x) →
    (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ «D».samples, ∀ l ∈ «D».label.support,
      ell^k*‖iteratedFDeriv ℝ (k+1) («D».phase l) x‖ ≤ P₁*«D».determinant) →
    (∀ k ≤ N, ∀ x ∈ «D».samples, ell^k*‖iteratedFDeriv ℝ (k+1) G x‖ ≤ G₀) →
    (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ «D».samples, (∑ i : Fin q, ell^k*‖iteratedFDeriv ℝ k
      (normalizedNormalShapeRow μ G (physicalShapeColumns «D».frame «D».strength i)) x‖) ≤ R₀*«D».determinant) →
    (∀ x ∈ «D».samples, ∀ i, ‖«D».kernel.inclusion x (u i)‖ ≤ V) →
    (∀ k ≤ N, ∀ x ∈ «D».samples, ell^k*‖iteratedFDeriv ℝ k «D».frame x‖ ≤ F₀ ∧
      ell^k*‖iteratedFDeriv ℝ k «D».strength x‖ ≤ E₀) →
    IntegerReturnInput «D».domain «D».samples «D».outerBody ell N «D».seed «D».forcing →
    ∃ (Ω : Set X) (δ : ℝ), IsOpen Ω ∧ «D».samples ⊆ Ω ∧ Ω ⊆ «D».domain ∧ 0 < δ ∧
      thickening δ «D».outerBody ⊆ Ω ∧ («D».buffered Ω).body = «D».body ∧
      («D».buffered Ω).Raw j β u e Fᵣ μ h P₀ (2*P₁) (2*R₀) V (physicalShapeRieszPrice j/α) F₀ E₀ cG G₀ N := by
  intro G ell sameB rg rf re normal gram floor minor high pos rows kernel ops input
  obtain ⟨Ω,δ,openΩ,keep,inside,hd,pad,det,geo⟩ := exists_buffered_physicalSourceRowGeometry j μ G «D».frame «D».strength
    openO sample compact body rg rf re normal («D».kernelDet j β u (h^«D».exponent))
    («D».continuousOn_kernelDet j β u _ openO inKernel phase) hg ha positive N gram floor minor pos rows ops
  refine ⟨Ω,δ,openΩ,keep,inside,hd,pad,«D».buffered_body inside (body.trans keep) input.2.2.1,?_⟩
  refine ⟨(half_le_self positive.le).trans small,openΩ,keep,inside.trans inChart,compact,body,height,fast,mass,
    fun l hl ↦ (phase l hl).mono inside,first,?_,geo.immersion,geo.gram,geo.position,?_,?_,?_,geo.normal,
    geo.components,geo.rows,geo.frameSmooth,geo.strengthSmooth,inside.trans inKernel,det,kernel,?_,geo.frameJets,
    input.1.mono inside,input.2.1.mono inside,fun x hx ↦ input.2.2.1 x (inside hx),input.2.2.2⟩
  · intro k h1 hk x hx l hl
    exact (high k h1 hk x hx l hl).trans_eq (by change P₁*«D».determinant = (2*P₁)*(«D».determinant/2); ring)
  · intro x _ v hv
    change 0 < «D».H x v v
    rw [sameH]
    exact real_inner_self_pos.mpr hv
  · intro x hx
    change Surjective («D».B x)
    rw [sameB]
    exact geo.onto x hx
  · intro x hx
    change PhysicalRowReading j μ G «D».frame «D».strength «D».B x
    rw [sameB]
    exact geo.reading x hx
  · intro x hx
    change ‖metricRowRightInverse («D».H x) («D».B x)‖ ≤ _
    rw [sameH,sameB]
    exact geo.inverse x hx

end WordSection

section LastSection
open Endpoint Installation.TerminalMetricBudget Installation.TerminalShapeBudget
open Installation.NativeAccelerationJets
open Installation.DonorGramJets (nativeScale)
open TerminalMetricBudget.InstalledPacket GlobalEmbedding.NormalPolar
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
variable {I Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype I] [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {W : E n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
variable {T : TerminalFourierData Reg Res Mode (E n) W} {data : SlowDebit.FourPartData Ord Res Ax Mode Site (E n)}
variable {S₀ : FourPartEntryMaterial T data} {hist : HistoryPrices} {shapeHist : ShapePrices}
variable {J m : ℕ} {C a anchorFee error oldWidth : ℝ} {F : ℕ → M → E (criticalDim n)}
variable {«D» : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M} {sl : ℕ → ℝ}
variable {e : OpenPartialHomeomorph M (E n)} {c z : E n} {s : {r : ℝ // 0 < r}}
local notation "Last" => AppliedLastWaveform (Donor := Donor) (Copy := Copy) T data S₀ hist shapeHist J q m
  C a anchorFee error oldWidth F «D» sl e c z s

/-- An actual physical terminal receipt supplies all its old normal rows on
the original compact observations. The whole open domain only needs to map
into the window's smooth domain. It need not consist of purchased samples. -/
theorem lastWave_sampled_rows (w : Last) {O Z : Set X} (openO : IsOpen O) (sample : Z ⊆ O)
    (inDomain : MapsTo (fun x ↦ lastWaveOffset w.window.center c s+x) O w.window.domain)
    (inSamples : MapsTo (fun x ↦ lastWaveOffset w.window.center c s+x) Z w.window.observations)
    {shapeTol gainPrice gainTol α Sm F₀ E₀ Vr : ℝ}
    (read : TerminalShapeReadingAt w.frame w.shape C shapeTol gainPrice gainTol)
    (half : shapeTol ≤ α/2)
    (ops : TerminalFrameStrengthBudget w.window w.frame J F₀ E₀ Vr)
    (model : JetBudget J nativeScale w.window.domain w.window.observations (terminalShapeModel w.window w.frame) Sm)
    (modelFloor : ∀ x ∈ w.window.observations, ∀ v : Q, α*‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel w.window w.frame x)‖)
    {N : ℕ} (order : N ≤ J) {ell Δ : ℝ} (he : 0 ≤ ell) (he₁ : ell ≤ 1) (heΔ : ell ≤ Δ) :
    let shift := fun x ↦ lastWaveOffset w.window.center c s+x
    let f := nativePosition (F (m+1) ∘ (e.symm : X → M)) c s
    let frame := terminalCarrierFrame w.window w.frame ∘ shift
    let strength := terminalHeldStrength w.frame w.window.C ∘ shift
    ContDiffOn ℝ ∞ frame O ∧ ContDiffOn ℝ ∞ strength O ∧
    (∀ x ∈ O, ∀ v, frame x (strength x v) ∈ firstJetNormal (fderiv ℝ f x)) ∧
    (∀ x ∈ Z, ∀ v : Q, (α/2)*‖v‖ ≤ ‖normalRowSynthesis w.window.μ f (physicalShapeColumns frame strength) x v‖) ∧
    (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, (∑ i : Fin q, ell^k*‖iteratedFDeriv ℝ k
      (normalizedNormalShapeRow w.window.μ f (physicalShapeColumns frame strength i)) x‖) ≤
      ((q : ℝ)*(shapeTol+Sm))*Δ) ∧
    ∀ k ≤ N, ∀ x ∈ Z, ell^k*‖iteratedFDeriv ℝ k frame x‖ ≤ F₀ ∧
      ell^k*‖iteratedFDeriv ℝ k strength x‖ ≤ E₀ := by
  intro shift f frame strength
  have smoothShift : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  have hC := zero_lt_one.trans_le w.geometry.valid.C_ge
  have fee : (shapeTol*w.window.C^2)/w.window.C^2+(0:ℝ)*(w.window.eOld+w.window.t+w.window.μ) = shapeTol := by
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hC.ne'),zero_mul,add_zero]
  have rows := terminal_old_row_jets w.window w.frame J w.shape.valid.μ_pos w.shape.valid.openDomain w.shape.valid.observed
    (shapeTol*w.window.C^2) 0 Sm (fee.symm ▸ read.1) model ops.absorbs
  rw [fee] at rows
  have shifted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : X → E} {P : ℝ}
      (table : JetBudget J nativeScale w.window.domain w.window.observations v P) (k : ℕ) (hk : k ≤ N)
      (x : X) (hx : x ∈ Z) : ‖iteratedFDeriv ℝ k (v ∘ shift) x‖ ≤ P := by
    have jet : iteratedFDeriv ℝ k (v ∘ shift) x = iteratedFDeriv ℝ k v (shift x) := by
      simpa only [Function.comp_def,shift,inv_one,one_smul,one_pow] using GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
        v (lastWaveOffset w.window.center c s) (one_ne_zero : (1:ℝ) ≠ 0) k x
    rw [jet]
    simpa only [nativeScale,one_pow,one_mul] using table.2.2 k (hk.trans order) (shift x) (inSamples hx)
  refine ⟨ops.frameReg.comp smoothShift.contDiffOn inDomain,ops.strengthReg.comp smoothShift.contDiffOn inDomain,?_,
    fun x hx ↦ lastWave_reference_floor w read half modelFloor x (inSamples hx),?_,?_⟩
  · intro x hx v
    obtain ⟨_,_,arrays⟩ := lastWave_native_arrays w
    let V := firstJetNormal (fderiv ℝ (w.window.old+w.window.Z) (shift x))
    have first : firstJetNormal (fderiv ℝ f x) = V := congrArg firstJetNormal (arrays x (inDomain hx)).1
    rw [first]
    change actualPolarOperator V.starProjection _ _ ∈ V
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  · intro k h1 hk x hx
    have power : ell^k ≤ Δ := by
      have := pow_le_pow_of_le_one he he₁ h1
      exact (by simpa only [pow_one] using this : ell^k ≤ ell).trans heΔ
    have each (i : Fin q) : ell^k*‖iteratedFDeriv ℝ k
        (normalizedNormalShapeRow w.window.μ f (physicalShapeColumns frame strength i)) x‖ ≤ (shapeTol+Sm)*Δ := by
      have eq := ((lastWave_native_row w i).mono inDomain).eventuallyEq_of_mem (openO.mem_nhds (sample hx))
      change ell^k*‖iteratedFDeriv ℝ k (normalizedNormalShapeRow w.window.μ f
        (fun y ↦ terminalCarrierColumn w.window w.frame i (shift y))) x‖ ≤ _
      rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds]
      exact (mul_le_mul power (shifted (rows i) k hk x hx) (norm_nonneg _) (he.trans heΔ)).trans_eq (mul_comm _ _)
    calc
      _ ≤ ∑ _i : Fin q, (shapeTol+Sm)*Δ := Finset.sum_le_sum fun i _ ↦ each i
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  · intro k hk x hx
    have bound (v : ℝ) (nonneg : 0 ≤ v) : ell^k*v ≤ v := mul_le_of_le_one_left nonneg (pow_le_one₀ he he₁)
    exact ⟨(bound _ (norm_nonneg _)).trans (shifted ops.frameTable k hk x hx),
      (bound _ (norm_nonneg _)).trans (shifted ops.strengthTable k hk x hx)⟩

/-- Pre-select the material costs before the final operation and use C's
measured error on its true samples. The complete old row and inverse are
assembled for the centered terminal graph without requiring an open set
of terminal measurements. -/
theorem exists_lastWave_reference_buffer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (j : H ≃ₗ[ℝ] SymmetricSquare X)
    (U : LastWaveMaterialMenu I n (criticalDim n) q) (J : ℕ) (shapeHist : ShapePrices) :
    ∃ μCap F₀ E₀ Sm : ℝ, 0 < μCap ∧ 0 ≤ F₀ ∧ 0 ≤ E₀ ∧ 0 ≤ Sm ∧
    ∀ {m : ℕ} {C a anchorFee error oldWidth : ℝ} {F : ℕ → M → Y}
      {«D» : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M} {sl : ℕ → ℝ}
      {e : OpenPartialHomeomorph M X} {c z : X} {s : {r : ℝ // 0 < r}}
      (w : AppliedLastWaveform (Donor := Donor) (Copy := Copy) T data S₀ hist shapeHist J q m
        C a anchorFee error oldWidth F «D» sl e c z s),
      w.window.μ ≤ μCap → AppliedLastMaterialGerms U w →
    ∀ (shapeTol gainPrice gainTol : ℝ), shapeTol ≤ U.conorm/2 →
      TerminalShapeReadingAt w.frame w.shape C shapeTol gainPrice gainTol →
    ∀ (O Z K : Set X), IsOpen O → Z ⊆ O → IsCompact K → K ⊆ Z →
    let shift := fun x ↦ lastWaveOffset w.window.center c s+x
    MapsTo shift O w.window.domain → MapsTo shift Z w.window.observations →
    let f := nativePosition (F (m+1) ∘ (e.symm : X → M)) c s
    let frame := terminalCarrierFrame w.window w.frame ∘ shift
    let strength := terminalHeldStrength w.frame w.window.C ∘ shift
    ∀ (N : ℕ) (g G₀ ell Δ : ℝ), N ≤ J → 0 < g → 0 ≤ ell → ell ≤ 1 → ell ≤ Δ → 0 < Δ →
    (∀ x ∈ Z, ∀ v : X, g*‖v‖^2 ≤ ‖fderiv ℝ f x v‖^2) →
    (∀ k ≤ N, ∀ x ∈ Z, ell^k*‖iteratedFDeriv ℝ (k+1) f x‖ ≤ G₀) →
    ∀ det : X → ℝ, ContinuousOn det O → (∀ x ∈ Z, Δ ≤ det x) →
    ∃ (Ω : Set X) (δ : ℝ), IsOpen Ω ∧ Z ⊆ Ω ∧ Ω ⊆ O ∧ 0 < δ ∧ thickening δ K ⊆ Ω ∧
      (∀ x ∈ Ω, Δ/2 ≤ det x) ∧ PhysicalSourceRowGeometry j w.window.μ f frame strength Ω Z ell (Δ/2) N
        g G₀ (2*((q : ℝ)*(shapeTol+Sm))) (physicalShapeRieszPrice j/(U.conorm/2)) F₀ E₀ := by
  obtain ⟨μCap,F₀,E₀,Vr,Sm,hCap,hF,hE,_,hSm,buy⟩ := exists_lastWave_material_prices
    (M := M) (Donor := Donor) (Copy := Copy) (T := T) (data := data) (S₀ := S₀) (hist := hist) U J shapeHist
  refine ⟨μCap,F₀,E₀,Sm,hCap,hF,hE,hSm,?_⟩
  intro m C a anchorFee error oldWidth F «D» sl e c z s w small raw shapeTol gainPrice gainTol half read
    O Z K openO samples compact body shift domain measured f frame strength N g G₀ ell Δ order hg he he₁ heΔ hd
    first position det dc minor
  obtain ⟨ops,model,modelFloor⟩ := buy w small raw
  obtain ⟨rf,re,normal,floor,rows,tables⟩ := lastWave_sampled_rows w openO samples domain measured
    read half ops model modelFloor order he he₁ heΔ
  have regShift : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  obtain ⟨offset,same,_⟩ := lastWave_native_arrays w
  have reg : ContDiffOn ℝ ∞ f O := by
    let u := w.window.μ⁻¹ • w.window.Z
    have update : w.window.Z = w.window.μ • u := by
      dsimp only [u]
      rw [smul_smul,mul_inv_cancel₀ w.shape.valid.μ_pos.ne',one_smul]
    have post : ContDiffOn ℝ ∞ (w.window.old+w.window.Z) w.window.domain :=
      w.shape.nativeOldSmooth.add (by rw [update]; exact w.shape.displacementSmooth.const_smul w.window.μ)
    exact (((post.comp regShift.contDiffOn domain).sub contDiffOn_const).congr (same.mono domain))
  exact exists_buffered_physicalSourceRowGeometry j w.window.μ f frame strength openO samples compact body
    reg rf re normal det dc hg (half_pos U.conorm_pos) hd N first floor minor position rows tables

end LastSection

section Transport
open Installation.FirstJetClass Installation.NativeAccelerationJets

/-- A finite observation table extends locally with the fixed additive cost
one. Both the weight and the purchased price precede selection of the local
neighborhood. No bound at arbitrarily high derivative order is required. -/
private theorem eventually_terminal_jet_price {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set X} (openO : IsOpen O) {x : X} (hx : x ∈ O) (N : ℕ) (wt : ℕ → ℝ) (P : ℝ)
    (f : I → X → E) (reg : ∀ i, ContDiffOn ℝ ∞ (f i) O)
    (paid : ∀ i k, k ≤ N → wt k*‖iteratedFDeriv ℝ k (f i) x‖ ≤ P) :
    ∀ᶠ y in 𝓝 x, ∀ i k, k ≤ N → wt k*‖iteratedFDeriv ℝ k (f i) y‖ ≤ P+1 := by
  have each (i : I) (j : Fin (N+1)) :
      ∀ᶠ y in 𝓝 x, wt j.val*‖iteratedFDeriv ℝ j.val (f i) y‖ < P+1 := by
    have hj := ContinuousOn.continuousOn_iteratedFDeriv (reg i) openO (by simp : (j.val : ℕ∞ω) ≤ ∞)
    have hc : ContinuousAt (fun y ↦ wt j.val*‖iteratedFDeriv ℝ j.val (f i) y‖) x :=
      continuousAt_const.mul (hj.continuousAt (openO.mem_nhds hx)).norm
    exact hc.tendsto.eventually_lt_const ((paid i j.val (by omega)).trans_lt (lt_add_one _))
  have all := eventually_all.mpr (fun i : I ↦ eventually_all.mpr (each i))
  filter_upwards [all] with y hy
  exact fun i k hk ↦ (hy i ⟨k,by omega⟩).le

/-- Prepay transport of the actual weighted Hessian, frame, strength, normal
columns and old shape rows when only the samples carry those finite prices.
The temporary open sets come from continuity with a fixed unit of slack.
The output tables are only on the original samples. -/
theorem exists_terminal_sampled_transport_prices (N : ℕ) (B a Hf Hu F₀ E₀ V Rold : ℝ)
    (ha : 0 < a) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ R₀ Fnew : ℝ, 0 ≤ R₀ ∧ 0 ≤ Fnew ∧
    ∀ (b μ Δ : ℝ) (ell : {r : ℝ // 0 < r}), (ell : ℝ) ≤ b → b ≤ 1 → (ell : ℝ) ≤ Δ → 0 < μ → μ ≤ 1 →
    ∀ (O Z : Set X), IsOpen O → Z ⊆ O → ∀ f fbar : X → Y,
    let v := μ⁻¹ • (fbar-f)
    ContDiffOn ℝ ∞ f O → ContDiffOn ℝ ∞ v O →
    (∀ x ∈ Z, fderiv ℝ f x ∈ firstJets B a) → (∀ x ∈ Z, ‖fderiv ℝ v x‖ ≤ a/48) →
    ∀ (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q),
    ContDiffOn ℝ ∞ frame O → ContDiffOn ℝ ∞ strength O →
    (∀ x ∈ O, ∀ u, frame x u ∈ firstJetNormal (fderiv ℝ f x)) →
    (∀ k ≤ N, ∀ x ∈ Z, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian f) x‖ ≤ Hf ∧
      b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian v) x‖ ≤ Hu ∧
      b^(k-1)*‖iteratedFDeriv ℝ k frame x‖ ≤ F₀ ∧ b^(k-1)*‖iteratedFDeriv ℝ k strength x‖ ≤ E₀) →
    let ν := physicalShapeColumns frame strength
    (∀ i k, k ≤ N → ∀ x ∈ Z, b^(k-1)*‖iteratedFDeriv ℝ k (ν i) x‖ ≤ V ∧
      b^(k-1)*‖iteratedFDeriv ℝ k (normalizedNormalShapeRow μ f (ν i)) x‖ ≤ Rold) →
    let updated := carrierTransportedFrame f fbar frame
    ∃ U : Set X, IsOpen U ∧ Z ⊆ U ∧ U ⊆ O ∧ ContDiffOn ℝ ∞ updated U ∧
      (∀ x ∈ U, ∀ u, updated x (strength x u) ∈ firstJetNormal (fderiv ℝ fbar x)) ∧
      (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, (∑ i : Fin q, (ell : ℝ)^k*‖iteratedFDeriv ℝ k
        (normalizedNormalShapeRow μ fbar (physicalShapeColumns updated strength i)) x‖) ≤ R₀*Δ) ∧
      ∀ k ≤ N, ∀ x ∈ Z, (ell : ℝ)^k*‖iteratedFDeriv ℝ k updated x‖ ≤ Fnew ∧
        (ell : ℝ)^k*‖iteratedFDeriv ℝ k strength x‖ ≤ E₀+1 := by
  classical
  obtain ⟨R₀,hR,priceRows⟩ := exists_carrier_transported_row_price (n := n) N (B+1) (a/2) (Hf+1) (Hu+1)
    (half_pos ha) (fun _ : Fin q ↦ V+1) (fun _ ↦ Rold+1)
  obtain ⟨K,hK,priceFrame⟩ := exists_carrier_transported_frame_price (n := n) (q := q) N
    (B+1) (a/2) (Hf+1) (Hu+1) (half_pos ha)
  refine ⟨R₀,(F₀+1)+2^N*K*(F₀+1),hR,by positivity,?_⟩
  intro b μ Δ ell eb hb1 ed hμ hμ1 O Z openO sample f fbar v hf hv first small frame strength rf re normal
    measured ν old updated
  let wt := fun k : ℕ ↦ b^(k-1)
  let g := fderiv ℝ f
  let d := fderiv ℝ v
  have rg := hf.fderiv_of_isOpen openO (m := ∞) (by simp)
  have rd := hv.fderiv_of_isOpen openO (m := ∞) (by simp)
  have hessF : ContDiffOn ℝ ∞ (ShapeResponse.rawHessian f) O := rg.fderiv_of_isOpen openO (m := ∞) (by simp)
  have hessV : ContDiffOn ℝ ∞ (ShapeResponse.rawHessian v) O := rd.fderiv_of_isOpen openO (m := ∞) (by simp)
  have smoothν (i : Fin q) : ContDiffOn ℝ ∞ (ν i) O := rf.clm_apply (re.clm_apply contDiffOn_const)
  have smoothRow := terminalSource_components openO μ f frame strength hf rf re (fun x hx u ↦ normal x hx _)
  let good : Set X := {y | y ∈ O ∧ g y ∈ firstJets (B+1) (a/2) ∧ ‖d y‖ ≤ (a/2)/12 ∧
    (∀ k ≤ N, wt k*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian f) y‖ ≤ Hf+1 ∧
      wt k*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian v) y‖ ≤ Hu+1 ∧
      wt k*‖iteratedFDeriv ℝ k frame y‖ ≤ F₀+1 ∧ wt k*‖iteratedFDeriv ℝ k strength y‖ ≤ E₀+1) ∧
    ∀ i k, k ≤ N → wt k*‖iteratedFDeriv ℝ k (ν i) y‖ ≤ V+1 ∧
      wt k*‖iteratedFDeriv ℝ k (normalizedNormalShapeRow μ f (ν i)) y‖ ≤ Rold+1}
  have keep : Z ⊆ interior good := by
    intro x hx
    have mem := sample hx
    have nb := openO.mem_nhds mem
    have gc : ContinuousAt g x := rg.continuousOn.continuousAt nb
    have dv : ContinuousAt d x := rd.continuousOn.continuousAt nb
    have upper := gc.norm.tendsto.eventually_lt_const ((first x hx).1.trans_lt (lt_add_one _))
    have low := (continuousAt_const.sub gc).norm.tendsto.eventually_lt_const
      (show ‖g x-g x‖ < a/2 by simpa only [sub_self,norm_zero] using half_pos ha)
    have vs := dv.norm.tendsto.eventually_lt_const (show ‖d x‖ < (a/2)/12 from (small x hx).trans_lt (by linarith))
    have localJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : X → E) (smooth : ContDiffOn ℝ ∞ h O)
        (P : ℝ) (pay : ∀ k ≤ N, wt k*‖iteratedFDeriv ℝ k h x‖ ≤ P) :
        ∀ᶠ y in 𝓝 x, ∀ k ≤ N, wt k*‖iteratedFDeriv ℝ k h y‖ ≤ P+1 :=
      (eventually_terminal_jet_price openO mem N wt P (fun _ : Unit ↦ h) (fun _ ↦ smooth)
        (fun _ ↦ pay)).mono (fun _ h' ↦ h' ())
    have h₁ := localJet _ hessF Hf (fun k hk ↦ (measured k hk x hx).1)
    have h₂ := localJet _ hessV Hu (fun k hk ↦ (measured k hk x hx).2.1)
    have h₃ := localJet _ rf F₀ (fun k hk ↦ (measured k hk x hx).2.2.1)
    have h₄ := localJet _ re E₀ (fun k hk ↦ (measured k hk x hx).2.2.2)
    have h₅ := eventually_terminal_jet_price openO mem N wt V ν smoothν (fun i k hk ↦ (old i k hk x hx).1)
    have h₆ := eventually_terminal_jet_price openO mem N wt Rold _ smoothRow (fun i k hk ↦ (old i k hk x hx).2)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [nb,upper,low,vs,h₁,h₂,h₃,h₄,h₅,h₆] with y hy hb hl hs a₁ a₂ a₃ a₄ a₅ a₆
    exact ⟨hy,⟨hb.le,terminal_operator_half (first x hx).2 hl.le⟩,hs.le,
      fun k hk ↦ ⟨a₁ k hk,a₂ k hk,a₃ k hk,a₄ k hk⟩,fun i k hk ↦ ⟨a₅ i k hk,a₆ i k hk⟩⟩
  let U := interior good
  have load (x : X) (hx : x ∈ U) : x ∈ good := interior_subset hx
  have inside : U ⊆ O := fun x hx ↦ (load x hx).1
  have hFirst := fun x hx ↦ (load x hx).2.1
  have hSmall := fun x hx ↦ (load x hx).2.2.1
  have rawHess (k : ℕ) (hk : k ≤ N) (x : X) (hx : x ∈ U) :
      wt k*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian f) x‖ ≤ Hf+1 ∧
      wt k*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian v) x‖ ≤ Hu+1 :=
    ⟨((load x hx).2.2.2.1 k hk).1,((load x hx).2.2.2.1 k hk).2.1⟩
  have frameOps := fun k hk x hx ↦ ((load x hx).2.2.2.1 k hk).2.2
  have frames := priceFrame (F₀+1) (E₀+1) (by linarith) (by linarith) b μ ell eb hb1 hμ hμ1
    U isOpen_interior f fbar (hf.mono inside) (hv.mono inside) hFirst hSmall rawHess frame strength
    (rf.mono inside) (re.mono inside) (fun x hx ↦ normal x (inside hx)) frameOps
  have rows := priceRows b ell Δ μ (ell.property.trans_le eb) hb1 ell.property.le eb ed hμ hμ1 U Z isOpen_interior keep
    f fbar (hf.mono inside) (hv.mono inside) hFirst hSmall frame strength (fun i ↦ (smoothν i).mono inside)
    (fun i x hx ↦ normal x (inside hx) _) rawHess (fun i k hk x hx ↦ (load x hx).2.2.2.2 i k hk)
  refine ⟨U,isOpen_interior,keep,inside,frames.1,?_,rows,fun k hk x hx ↦ frames.2.2 k hk x (keep hx)⟩
  intro x hx u
  change GlobalEmbedding.NormalPolar.actualPolarOperator (firstJetNormal (fderiv ℝ fbar x)).starProjection _ _ ∈ _
  rw [GlobalEmbedding.NormalPolar.actualPolarOperator_eq_compression_formula]
  exact SetLike.coe_mem _

/-- At each original sample the divided movement of its actual synthesis
operator is controlled by the three derivatives of the divided displacement.
The only neighborhood requirement here is the germ of the original normal
columns, already supplied by the terminal material on O. -/
theorem exists_terminal_sampled_comparison_floor (B a R α : ℝ) (ha : 0 < a) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ a/48 ∧
      ∀ (f fbar : X → Y) (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ (O Z : Set X), IsOpen O → Z ⊆ O →
      let u := μ⁻¹ • (fbar-f)
      ContDiffOn ℝ ∞ f O → ContDiffOn ℝ ∞ u O →
      (∀ x ∈ Z, fderiv ℝ f x ∈ firstJets B a ∧ ‖ShapeResponse.rawHessian f x‖ ≤ R ∧
        ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖ ≤ R) →
      (∀ x ∈ Z, ‖fderiv ℝ u x‖ ≤ δ ∧ ‖ShapeResponse.rawHessian u x‖ ≤ δ ∧
        ‖fderiv ℝ (ShapeResponse.rawHessian u) x‖ ≤ δ) →
      ∀ (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q),
      let ν := physicalShapeColumns frame strength
      (∀ i, ContDiffOn ℝ ∞ (ν i) O) →
      (∀ i, ∀ x ∈ O, ν i x ∈ firstJetNormal (fderiv ℝ f x)) →
      (∀ i, ∀ x ∈ Z, ‖ν i x‖ ≤ R ∧ ‖fderiv ℝ (ν i) x‖ ≤ R) →
      (∀ x ∈ Z, ∀ v : Q, α*‖v‖ ≤ ‖normalRowSynthesis μ f ν x v‖) →
      let updated := carrierTransportedFrame f fbar frame
      ∀ x ∈ Z, ∀ v : Q, (α/2)*‖v‖ ≤ ‖normalRowSynthesis μ fbar (physicalShapeColumns updated strength) x v‖ := by
  classical
  let R' := max R 1
  have hR : R ≤ R' := le_max_left _ _
  have hR1 : 1 ≤ R' := le_max_right _ _
  obtain ⟨K,hK,price⟩ := ShapeOperator.exists_uniform_actualRow_operator_bound
    (E := X) (F := Y) (Finset.univ : Finset (Fin q)) B a R' ha (zero_le_one.trans hR1)
  let δ := min 1 (min (a/48) (α/(2*(K+1))))
  have positive : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have upper : δ ≤ a/48 := (min_le_right ..).trans (min_le_left ..)
  have pay : K*δ ≤ α/2 := by
    have paid := (le_div_iff₀ (by positivity : 0 < 2*(K+1))).mp
      (show δ ≤ α/(2*(K+1)) from (min_le_right ..).trans (min_le_right ..))
    nlinarith only [paid,positive.le]
  refine ⟨δ,positive,upper,?_⟩
  intro f fbar μ hμ hμ1 O Z openO sample u rf ru old scale frame strength ν rν normal col floor updated x hx
  let ν' := physicalShapeColumns updated strength
  let Sold := normalRowSynthesis μ f ν x
  let Snew := normalRowSynthesis μ fbar ν' x
  have update : f+μ • u = fbar := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
    abel
  have normal' (i : Fin q) (y : X) : ν' i y ∈ firstJetNormal (fderiv ℝ fbar y) := by
    change GlobalEmbedding.NormalPolar.actualPolarOperator (firstJetNormal (fderiv ℝ fbar y)).starProjection _ _ ∈ _
    rw [GlobalEmbedding.NormalPolar.actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have rowEq (i : Fin q) (v w : X) : ShapeResponse.dividedEntry f u μ (ν i) v w x =
      normalizedNormalShapeRow μ fbar (ν' i) x v w - normalizedNormalShapeRow μ f (ν i) x v w := by
    have e₁ := normalizedNormalShapeRow_eqOn_hessian μ fbar (ν' i) (fun y (_ : y ∈ O) ↦ normal' i y) (sample hx)
    have e₂ := normalizedNormalShapeRow_eqOn_hessian μ f (ν i) (normal i) (sample hx)
    rw [congrArg (fun A : Form ↦ A v w) e₁,congrArg (fun A : Form ↦ A v w) e₂]
    change μ⁻¹*(inner ℝ (ShapeResponse.transportedColumn f u μ (ν i) x) (ShapeResponse.rawHessian (f+μ • u) x v w)-
      inner ℝ (ν i x) (ShapeResponse.rawHessian f x v w)) =
      μ⁻¹*inner ℝ (ν' i x) (ShapeResponse.rawHessian fbar x v w)-μ⁻¹*inner ℝ (ν i x) (ShapeResponse.rawHessian f x v w)
    unfold ShapeResponse.transportedColumn
    have hcong : ∀ g₁ g₂ : X → Y, g₁ = g₂ →
        μ⁻¹ * (inner ℝ (GlobalEmbedding.NormalPolar.actualPolarOperator (firstJetNormal (fderiv ℝ g₁ x)).starProjection
          (firstJetNormal (fderiv ℝ f x)).starProjection (ν i x)) (ShapeResponse.rawHessian g₁ x v w) -
          inner ℝ (ν i x) (ShapeResponse.rawHessian f x v w)) =
        μ⁻¹ * inner ℝ (GlobalEmbedding.NormalPolar.actualPolarOperator (firstJetNormal (fderiv ℝ g₂ x)).starProjection
          (firstJetNormal (fderiv ℝ f x)).starProjection (ν i x)) (ShapeResponse.rawHessian g₂ x v w) -
        μ⁻¹ * inner ℝ (ν i x) (ShapeResponse.rawHessian f x v w) := by
      rintro _ _ rfl; exact mul_sub _ _ _
    exact hcong (f + μ • u) fbar update
  have gap : ‖Snew-Sold‖ ≤ K*δ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hK.le positive.le)
    intro t unit
    let scalar := fun i : Fin q ↦ fun _ : X ↦ t i
    have bound := price f u O openO (rf.of_le (by simp)) (ru.of_le (by simp)) x (sample hx)
      (old x hx).1 μ δ hμ hμ1 positive.le (min_le_left ..) (by linarith only [upper,ha])
      ((old x hx).2.1.trans hR) ((old x hx).2.2.trans hR) (scale x hx).1 (scale x hx).2.1 (scale x hx).2.2 ν scalar
      (fun i _ ↦ ⟨((rν i).contDiffAt (openO.mem_nhds (sample hx))).differentiableAt (by simp),
        differentiableAt_const _,Filter.Eventually.mono (openO.mem_nhds (sample hx)) (fun y hy ↦ normal i y hy),
        ((col i x hx).1.trans hR),((col i x hx).2.trans hR),(PiLp.norm_apply_le t i).trans (unit.le.trans hR1),
        by dsimp only [scalar]; rw [fderiv_const_apply,norm_zero]; exact zero_le_one.trans hR1⟩)
    have reading : ShapeOperator.actualRow Finset.univ f u μ ν scalar x = (Snew-Sold) t := by
      ext v w
      change ShapeOperator.actualRow Finset.univ f u μ ν scalar x v w = Snew t v w - Sold t v w
      rw [ShapeOperator.actualRow_apply]
      dsimp only [Snew,Sold]
      rw [normalRowSynthesis_apply,normalRowSynthesis_apply]
      simp only [_root_.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [rowEq i v w]
      exact mul_sub _ _ _
    rw [← reading]
    exact bound.2.1
  apply terminal_operator_half (floor x hx)
  rw [norm_sub_rev]
  exact gap.trans pay

/-- Feed the original reference samples and the actual divided comparison
displacement into both pointwise transport estimates. The open set used by
the inverse is selected afterwards. Its rank floors follow from the new
operator on the unchanged sample set, and the first price and the determinant
refer to that same comparison. -/
theorem exists_sampled_physicalComparison_geometry {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (N : ℕ) (B a R α Hf Hu F₀ E₀ V Rold : ℝ) (ha : 0 < a) (hα : 0 < α) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ low R₀ Fnew : ℝ, 0 < low ∧ 0 ≤ R₀ ∧ 0 ≤ Fnew ∧
    ∀ (b μ Δ : ℝ) (ell : {r : ℝ // 0 < r}), (ell : ℝ) ≤ b → b ≤ 1 → (ell : ℝ) ≤ Δ → 0 < μ → μ ≤ 1 →
    ∀ O Z K : Set X, IsOpen O → Z ⊆ O → IsCompact K → K ⊆ Z → ∀ f fbar : X → Y,
    let u := μ⁻¹ • (fbar-f)
    ContDiffOn ℝ ∞ f O → ContDiffOn ℝ ∞ u O →
    (∀ x ∈ Z, fderiv ℝ f x ∈ firstJets B a ∧ ‖ShapeResponse.rawHessian f x‖ ≤ R ∧
      ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖ ≤ R) →
    (∀ x ∈ Z, ‖fderiv ℝ u x‖ ≤ low ∧ ‖ShapeResponse.rawHessian u x‖ ≤ low ∧
      ‖fderiv ℝ (ShapeResponse.rawHessian u) x‖ ≤ low) →
    ∀ (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q),
    ContDiffOn ℝ ∞ frame O → ContDiffOn ℝ ∞ strength O →
    (∀ x ∈ O, ∀ v, frame x v ∈ firstJetNormal (fderiv ℝ f x)) →
    let ν := physicalShapeColumns frame strength
    (∀ i, ∀ x ∈ Z, ‖ν i x‖ ≤ R ∧ ‖fderiv ℝ (ν i) x‖ ≤ R) →
    (∀ x ∈ Z, ∀ t : Q, α*‖t‖ ≤ ‖normalRowSynthesis μ f ν x t‖) →
    (∀ k ≤ N, ∀ x ∈ Z, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian f) x‖ ≤ Hf ∧
      b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖ ≤ Hu ∧
      b^(k-1)*‖iteratedFDeriv ℝ k frame x‖ ≤ F₀ ∧ b^(k-1)*‖iteratedFDeriv ℝ k strength x‖ ≤ E₀) →
    (∀ i k, k ≤ N → ∀ x ∈ Z, b^(k-1)*‖iteratedFDeriv ℝ k (ν i) x‖ ≤ V ∧
      b^(k-1)*‖iteratedFDeriv ℝ k (normalizedNormalShapeRow μ f (ν i)) x‖ ≤ Rold) →
    ∀ (cG G₀ : ℝ), 0 < cG → (∀ x ∈ Z, ∀ v : X, cG*‖v‖^2 ≤ ‖fderiv ℝ fbar x v‖^2) →
    (∀ k ≤ N, ∀ x ∈ Z, (ell : ℝ)^k*‖iteratedFDeriv ℝ (k+1) fbar x‖ ≤ G₀) →
    ∀ det : X → ℝ, ContinuousOn det O → (∀ y ∈ Z, Δ ≤ det y) →
    ∃ (Ω : Set X) (δ : ℝ), IsOpen Ω ∧ Z ⊆ Ω ∧ Ω ⊆ O ∧ 0 < δ ∧ thickening δ K ⊆ Ω ∧
      (∀ x ∈ Ω, Δ/2 ≤ det x) ∧ PhysicalSourceRowGeometry j μ fbar (carrierTransportedFrame f fbar frame)
        strength Ω Z ell (Δ/2) N cG G₀ (2*R₀) (physicalShapeRieszPrice j/(α/2)) Fnew (E₀+1) := by
  obtain ⟨low,hLow,small,openShape⟩ := exists_terminal_sampled_comparison_floor (n := n) (q := q) B a R α ha hα
  obtain ⟨R₀,Fnew,hR,hFnew,transport⟩ := exists_terminal_sampled_transport_prices (n := n) (q := q)
    N B a Hf Hu F₀ E₀ V Rold ha hF hE
  refine ⟨low,R₀,Fnew,hLow,hR,hFnew,?_⟩
  intro b μ Δ ell eb hb1 ed hμ hμ1 O Z K openO sample compact body f fbar u rf ru old motion frame strength
    rframe restr normal ν col refFloor hess oldRows cG G₀ hg gram pos det dc minor
  have smoothν (i : Fin q) : ContDiffOn ℝ ∞ (ν i) O := rframe.clm_apply (restr.clm_apply contDiffOn_const)
  have sf := openShape f fbar μ hμ hμ1 O Z openO sample rf ru old motion frame strength smoothν
    (fun i x hx ↦ normal x hx _) col refFloor
  obtain ⟨U,openU,keep,inside,rt,normal',rows,ops⟩ := transport b μ Δ ell eb hb1 ed hμ hμ1 O Z openO sample
    f fbar rf ru (fun x hx ↦ (old x hx).1) (fun x hx ↦ (motion x hx).1.trans small) frame strength
    rframe restr normal hess oldRows
  have upd : f+μ • u = fbar := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
    abel
  have smooth : ContDiffOn ℝ ∞ fbar O := upd ▸ (rf.add (ru.const_smul μ))
  obtain ⟨Ω,δ,op,stay,subU,hd,pad,hdet,geometry⟩ := exists_buffered_physicalSourceRowGeometry j μ fbar
    (carrierTransportedFrame f fbar frame) strength openU keep compact body (smooth.mono inside) rt (restr.mono inside)
    normal' det (dc.mono inside) hg (half_pos hα) (ell.property.trans_le ed) N gram sf minor pos rows ops
  exact ⟨Ω,δ,op,stay,subU.trans inside,hd,pad,hdet,geometry⟩

end Transport

section Physical
variable {«ι» M : Type*} [Fintype «ι»] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))

/-- A closed sample at the edge of a physical cutoff still receives the
actual divided displacement Hessian. The positive derivative of its centered
position is exactly the derivative of the smoothed native field. The kernel
gain of three pays b^(k-1) after taking k+2 derivatives. -/
theorem exists_terminal_sampled_displacement (A : BufferedScalarAtlas «ι» n M) (m N : ℕ)
    (t : ℝ) (ht : 0 < t) :
    ∃ ρ Hu : ℝ, 0 < ρ ∧ 0 ≤ Hu ∧ ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (μ b : ℝ), 0 < μ → 0 < b → b ≤ 1 → 2*b ≤ A.radius → ∀ (F W : M → Y)
      (hW : ContMDiff IM IY ∞ W), ‖A.lowPosition c s W hW‖ ≤ ρ →
      ∀ («D» : SymmetricTensorSection (I := IM) (M := M)) (i : «ι»),
      let pair := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W «D»
      let Fbar := installedPosition F pair.1 ((s : ℝ)*μ)
      let f := nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s
      let fbar := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
      let u := μ⁻¹ • (fbar-f)
      ∀ x ∈ A.observationSet c s i,
        (‖fderiv ℝ u x‖ ≤ t ∧ ‖ShapeResponse.rawHessian u x‖ ≤ t ∧ ‖fderiv ℝ (ShapeResponse.rawHessian u) x‖ ≤ t) ∧
        ∀ k ≤ N, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖ ≤ Hu := by
  obtain ⟨ρ,hρ,hρ1,raw⟩ := A.exists_common_lowPosition_radius (F := Y) ht
  obtain ⟨C,hC,high⟩ := exists_smoothed_displacement_first_array_gain A m (N+1)
  refine ⟨ρ,max C t,hρ,hC.trans (le_max_left ..),?_⟩
  intro c s hs μ b hμ hb hb1 hbuf F W hW low «D» i pair Fbar f fbar u x hx
  let E := A.nativeCharts c s i
  let SW := A.smoothMap c s m b W
  let U := SW ∘ (E.symm : X → M)
  have smooth := A.smoothMap_contMDiff c s m b hW
  have reg : ContDiffAt ℝ ∞ U x := ((smooth _).comp x (contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s)
    (nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s hx))).contDiffAt
  have eq : pair.1 = SW := (A.smoothMap_eq_physical c s m hb W).symm
  have centered : u = U-fun _ ↦ U 0 := by
    change μ⁻¹ • (nativePosition (installedPosition F pair.1 ((s : ℝ)*μ) ∘ ((A.chart i).symm : X → M)) (c i) s -
      nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) = _
    rw [eq]
    funext y
    change μ⁻¹ • ((s : ℝ)⁻¹ • ((F (E.symm y)+((s : ℝ)*μ) • SW (E.symm y))-
      (F ((A.chart i).symm (c i))+((s : ℝ)*μ) • SW ((A.chart i).symm (c i))))-
      (s : ℝ)⁻¹ • (F (E.symm y)-F ((A.chart i).symm (c i)))) = U y-U 0
    have origin : E.symm (0 : X) = (A.chart i).symm (c i) := by
      change (A.chart i).symm (c i+(s : ℝ) • (0:X)) = _
      rw [smul_zero,add_zero]
    change _ = SW (E.symm y)-SW (E.symm (0:X))
    rw [origin,add_sub_add_comm,smul_add,add_sub_cancel_left,← smul_sub,smul_smul,smul_smul]
    have hmul : (μ⁻¹ * (s : ℝ)⁻¹) * ((s : ℝ) * μ) = 1 := by
      field_simp [hμ.ne', s.property.ne']
    rw [hmul, one_smul]
  have jets (j : ℕ) (hj : 1 ≤ j) : iteratedFDeriv ℝ j u x = iteratedFDeriv ℝ j U x := by
    have sj : ContDiffAt ℝ j U x := reg.of_le (by simp)
    rw [centered,iteratedFDeriv_sub_apply sj contDiffAt_const,iteratedFDeriv_const_of_ne (by omega : j ≠ 0) (U 0),
      Pi.zero_apply,sub_zero]
  have li := (raw c s hs m b hb hbuf W hW low).2
  have lowTable := (A.lowPosition_norm_le_iff c s SW smooth ht.le).mp li.le
  have pay (j : ℕ) (hj : 1 ≤ j) (top : j ≤ 3) : ‖iteratedFDeriv ℝ j u x‖ ≤ t := by
    rw [jets j hj]
    exact lowTable i j top x hx
  have h₁ : ‖fderiv ℝ u x‖ ≤ t := by simpa only [norm_iteratedFDeriv_one] using pay 1 (by decide) (by decide)
  have bounds := ShapeResponse.raw_jet_norms u x
  have h₂ := bounds.1.le.trans (pay 2 (by decide) (by decide))
  have h₃ := bounds.2.le.trans (pay 3 (by decide) (by decide))
  refine ⟨⟨h₁,h₂,h₃⟩,?_⟩
  intro k hk
  cases k with
  | zero =>
    simpa only [Nat.zero_sub,pow_zero,one_mul,norm_iteratedFDeriv_zero] using h₂.trans (le_max_right C t)
  | succ l =>
    have gain := high c s hs b hb hb1 hbuf W hW (l+2) (by omega) (by omega) i x hx
    have H : ‖iteratedFDeriv ℝ (l+1) (ShapeResponse.rawHessian u) x‖ = ‖iteratedFDeriv ℝ (l+3) U x‖ := by
      simp only [ShapeResponse.rawHessian,norm_iteratedFDeriv_fderiv,jets (l+3) (by omega)]
    rw [H]
    have fee := (mul_le_mul_of_nonneg_left (low.trans hρ1) hC).trans_eq (mul_one C)
    simpa only [Nat.add_sub_cancel, Nat.succ_sub_one] using gain.trans (fee.trans (le_max_left C t))

/-- The analytic comparison supplies both of the map measurements used in
the buffered geometry theorem at every original sample, even where that
sample is on the boundary of the cutoff support. Both positions use the
same physical pair and the same native scale. -/
theorem PhysicalCorrectionOrderAt.sampled_centered_map {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : {r : ℝ // 0 < r}} (hs : (s : ℝ) ≤ 1) {B : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {F : M → Y} {μ L a ρ : ℝ} {r N : ℕ} {p : PhysicalIterationState (n := n) (M := M)}
    (ha : 0 < a) (source : PhysicalCorrectionOrderAt A c s B g F μ L a ρ r N p)
    (i : «ι») (Z : Set X) (observed : Z ⊆ A.observationSet c s i) {ell : ℝ} (he : 0 ≤ ell)
    (eb : ell ≤ p.width*p.amplitude^(B r).ε) :
    let Fbar := physicalSourceComparison A s (B r) g F μ p
    let f := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
    (∀ x ∈ Z, ∀ v : X, a^2*‖v‖^2 ≤ ‖fderiv ℝ f x v‖^2) ∧
    ∀ k ≤ N, ∀ x ∈ Z, ell^k*‖iteratedFDeriv ℝ (k+1) f x‖ ≤ max L 1 := by
  intro Fbar f
  let b := p.width*p.amplitude^(B r).ε
  let σ := (s : ℝ)*μ
  let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  have hb : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have eq := smoothedCorrectionPair_eq_physical A c s (B r).grade hb p.position «D»
  have smoothF : ContMDiff IM IY ∞ Fbar := source.1.2.1.comparisonSmooth
  have price := source.carrier_map_prices hs ha i Z Z Subset.rfl observed ell he eb
  change (let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
          let V := (smoothedCorrectionPair (B r).grade b atlas.part atlas.chart atlas.cutoff p.position «D»).1
          let localG := nativeReferenceMap A c s (installedPosition F V σ) i
          ContDiffOn ℝ ∞ localG Z ∧ (∀ x ∈ Z, Injective (fderiv ℝ localG x)) ∧
          (∀ x ∈ Z, ∀ v : X, a^2*‖v‖^2 ≤ ‖fderiv ℝ localG x v‖^2) ∧
          ∀ k ≤ N, ∀ x ∈ Z, ell^k*‖iteratedFDeriv ℝ (k+1) localG x‖ ≤ max L 1) at price
  dsimp only [TransferAtlas.ofBufferedScalarAtlas] at price
  rw [eq] at price
  let gbar := nativeReferenceMap A c s Fbar i
  let v := (s : ℝ)⁻¹ • Fbar ((A.chart i).symm (c i))
  have centered : f = fun y ↦ gbar y-v := by
    funext y
    exact smul_sub _ _ _
  have first (x : X) : fderiv ℝ f x = fderiv ℝ gbar x := by rw [centered,fderiv_sub_const]
  refine ⟨fun x hx v ↦ by rw [first]; exact price.2.2.1 x hx v,?_⟩
  intro k hk x hx
  rw [← nativeReferenceMap_eq_centered_jet A c s Fbar smoothF i x (observed hx) (k+1) (by omega)]
  exact price.2.2.2 k hk x hx

/-- A constant translation of the ambient target does not change the actual
material row, kernel chart, Riesz inverse or any positive position jet. This
moves the constructed centered geometry into the original global coordinate
reading used by the mixed word. -/
theorem PhysicalSourceRowGeometry.of_centered {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare X) {μ : ℝ} {G f : X → Y}
    (off : Y) (same : f = fun y ↦ G y-off) {frame : X → Q →L[ℝ] Y} {strength : X → Q →L[ℝ] Q}
    {O Z : Set X} (openO : IsOpen O) (sample : Z ⊆ O)
    {ell Δ : ℝ} {N : ℕ} {g G₀ R Rb F₀ E₀ : ℝ}
    (geo : PhysicalSourceRowGeometry j μ f frame strength O Z ell Δ N g G₀ R Rb F₀ E₀) :
    PhysicalSourceRowGeometry j μ G frame strength O Z ell Δ N g G₀ R Rb F₀ E₀ := by
  have df : fderiv ℝ f = fderiv ℝ G := by funext x; rw [same,fderiv_sub_const]
  have und : G = fun z ↦ f z+off := by funext z; rw [same,sub_add_cancel]
  have smooth : ContDiffOn ℝ ∞ G O := by
    rw [und]
    exact geo.smooth.add contDiffOn_const
  have eq (i : Fin q) : normalizedNormalShapeRow μ f (physicalShapeColumns frame strength i) =
      normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i) := by
    funext x
    simp only [normalizedNormalShapeRow,nativeSecondFormArray,df]
  have eqB : physicalMaterialShapeRow j μ f frame strength = physicalMaterialShapeRow j μ G frame strength := by
    unfold physicalMaterialShapeRow
    simp only [eq]
  refine ⟨smooth,by simpa only [df] using geo.immersion,by simpa only [df] using geo.gram,?_,
    eqB ▸ geo.rowSmooth,by simpa only [eqB] using geo.onto,fun x hx ↦ physicalMaterialShapeRow_read j μ G frame strength
      (smooth.contDiffAt (openO.mem_nhds hx)),by simpa only [df] using geo.normal,
    fun i ↦ eq i ▸ geo.components i,by simpa only [eq] using geo.rows,geo.frameSmooth,geo.strengthSmooth,
    by simpa only [eqB] using geo.inverse,geo.frameJets⟩
  intro k hk x hx
  have sx : ContDiffAt ℝ (k+1 : ℕ) G x := (smooth.contDiffAt (openO.mem_nhds (sample hx))).of_le (by simp)
  have pos := geo.position k hk x hx
  rw [same] at pos
  change ell^k * ‖iteratedFDeriv ℝ (k+1) (G - fun _ ↦ off) x‖ ≤ G₀ at pos
  rw [iteratedFDeriv_sub_apply sx contDiffAt_const,iteratedFDeriv_const_of_ne (by omega : k+1 ≠ 0) off,
    Pi.zero_apply,sub_zero] at pos
  exact pos

end Physical
end CriticalEmbedding.Convergence
