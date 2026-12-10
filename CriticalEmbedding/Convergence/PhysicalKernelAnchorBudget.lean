import CriticalEmbedding.Convergence.PhysicalCarrierObservationWindows
import CriticalEmbedding.Correction.IntegerCarriers

/-!
# Prices of the actual kernel graph at a material center

The full anchor inequality uses two measurements. Kernel coordinates see
the component in the kernel, and the actual priced right inverse lifts
the row value. The fixed model of the kernel can be Euclidean or endowed
with any fixed finite-dimensional norm. The moving row does not enter
the price of converting this fixed norm to Euclidean coordinates.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped NNReal ContDiff Topology BigOperators
namespace CriticalEmbedding.Convergence
open CriticalEmbedding.Phase1 Correction.IntegerCarriers Correction.Phase1 Endpoint Smoothing NewBatch09 Installation Installation.PolarGap
set_option quotPrecheck false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

section Anchor
variable {X S W F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {B : X → S →L[ℝ] W} {i : X}

/-- An upper price for the kernel inclusion, the fixed coordinate read
and the right inverse gives a positive joint reserve, including in
dimension zero. -/
def materialKernelAnchor (inc coord right : ℝ≥0) : ℝ :=
  1/(1+(inc:ℝ)+(1+(inc:ℝ)*(coord:ℝ))*(right:ℝ))

theorem materialKernelAnchor_pos (inc coord right : ℝ≥0) : 0 < materialKernelAnchor inc coord right := by
  unfold materialKernelAnchor
  positivity

theorem kernelAnchor_of_model_prices (c : KernelAtlasChart B F i) (o : X)
    (inc coord right : ℝ≥0) (R : W →L[ℝ] S) (inverse : Function.RightInverse R (B o))
    (kernel : ∀ v : (B o).ker, ‖(v : S)‖ ≤ (inc:ℝ)*‖c.coordinates (v : S)‖)
    (reader : ∀ v : S, ‖c.coordinates v‖ ≤ (coord:ℝ)*‖v‖) (lift : ‖R‖ ≤ right) (s : S) :
    materialKernelAnchor inc coord right*‖s‖ ≤ ‖c.coordinates s‖+‖B o s‖ := by
  let w := R (B o s)
  let k : (B o).ker := ⟨s-w,by change B o (s-R (B o s)) = 0; rw [map_sub,inverse (B o s),sub_self]⟩
  have hw : ‖w‖ ≤ (right:ℝ)*‖B o s‖ := (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right lift (norm_nonneg _))
  have hk : ‖(k:S)‖ ≤ (inc:ℝ)*(‖c.coordinates s‖+(coord:ℝ)*‖w‖) := by
    apply (kernel k).trans
    apply mul_le_mul_of_nonneg_left _ inc.property
    change ‖c.coordinates (s-w)‖ ≤ _
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (reader w))
  have split : ‖s‖ ≤ ‖(k:S)‖+‖w‖ := by
    change ‖s‖ ≤ ‖s-w‖+‖w‖
    simpa only [sub_add_cancel] using norm_add_le (s-w) w
  have d : 0 < 1+(inc:ℝ)+(1+(inc:ℝ)*(coord:ℝ))*(right:ℝ) := by positivity
  have coefficient : 0 ≤ 1+(inc:ℝ)*(coord:ℝ) := by positivity
  have splitPaid : ‖s‖ ≤ (inc:ℝ)*‖c.coordinates s‖+((1+(inc:ℝ)*(coord:ℝ))*(right:ℝ))*‖B o s‖ := by
    calc
      _ ≤ (inc:ℝ)*(‖c.coordinates s‖+(coord:ℝ)*‖w‖)+‖w‖ := split.trans (add_le_add hk le_rfl)
      _ = (inc:ℝ)*‖c.coordinates s‖+(1+(inc:ℝ)*(coord:ℝ))*‖w‖ := by ring
      _ ≤ (inc:ℝ)*‖c.coordinates s‖+(1+(inc:ℝ)*(coord:ℝ))*((right:ℝ)*‖B o s‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hw coefficient)
      _ = _ := by ring
  unfold materialKernelAnchor
  rw [show (1/(1+(inc:ℝ)+(1+(inc:ℝ)*(coord:ℝ))*(right:ℝ)))*‖s‖ =
      ‖s‖/(1+(inc:ℝ)+(1+(inc:ℝ)*(coord:ℝ))*(right:ℝ)) by ring]
  apply (div_le_iff₀ d).2
  apply splitPaid.trans
  have hi : (inc:ℝ) ≤ 1+(inc:ℝ)+(1+(inc:ℝ)*(coord:ℝ))*(right:ℝ) := by
    have hprod : 0 ≤ (1+(inc:ℝ)*(coord:ℝ))*(right:ℝ) := mul_nonneg coefficient right.property
    linarith only [hprod]
  have hr : (1+(inc:ℝ)*(coord:ℝ))*(right:ℝ) ≤ 1+(inc:ℝ)+(1+(inc:ℝ)*(coord:ℝ))*(right:ℝ) := by
    linarith only [inc.property]
  calc
    (inc:ℝ)*‖c.coordinates s‖+((1+(inc:ℝ)*(coord:ℝ))*(right:ℝ))*‖B o s‖
      ≤ (1+(inc:ℝ)+(1+(inc:ℝ)*(coord:ℝ))*(right:ℝ))*‖c.coordinates s‖ +
        (1+(inc:ℝ)+(1+(inc:ℝ)*(coord:ℝ))*(right:ℝ))*‖B o s‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hi (norm_nonneg _)) (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
    _ = (‖c.coordinates s‖+‖B o s‖)*(1+(inc:ℝ)+(1+(inc:ℝ)*(coord:ℝ))*(right:ℝ)) := by ring

/-- If the center already has an elected kernel graph, use its own
inclusion and coordinates. Its fiber equivalence proves the estimate
on the center kernel without a second choice of frame. -/
theorem kernelAnchor_of_actual_chart (c : KernelAtlasChart B F i) (o : X) (inO : o ∈ c.domain)
    (right : ℝ≥0) (R : W →L[ℝ] S) (inverse : Function.RightInverse R (B o)) (lift : ‖R‖ ≤ right) :
    ∀ s : S, materialKernelAnchor ‖c.inclusion o‖₊ ‖c.coordinates‖₊ right*‖s‖ ≤ ‖c.coordinates s‖+‖B o s‖ := by
  apply kernelAnchor_of_model_prices c o _ _ _ R inverse _ _ lift
  · intro k
    have val : c.inclusion o (c.coordinates k) = (k:S) := by
      rw [c.inclusion_eq o inO,c.coordinates_eq o inO,ContinuousLinearEquiv.apply_symm_apply]
    simpa only [val, coe_nnnorm] using (c.inclusion o).le_opNorm (c.coordinates k)
  · exact fun v ↦ c.coordinates.le_opNorm v

/-- Price a finite menu of normed model conversions before any of the
physical center maps is elected. The row-inverse prices are the fixed
positive-stage prices purchased from the shape reserve. -/
def finiteMaterialKernelAnchor {I : Type*} [Fintype I] (inc coord right : I → ℝ≥0) : ℝ :=
  materialKernelAnchor (∑ i,inc i) (∑ i,coord i) (∑ i,right i)

theorem finiteMaterialKernelAnchor_pos {I : Type*} [Fintype I] (inc coord right : I → ℝ≥0) :
    0 < finiteMaterialKernelAnchor inc coord right := materialKernelAnchor_pos _ _ _

theorem finiteMaterialKernelAnchor_spec {I : Type*} [Fintype I] (inc coord right : I → ℝ≥0) (a : I)
    (c : KernelAtlasChart B F i) (o : X) (R : W →L[ℝ] S) (inverse : Function.RightInverse R (B o))
    (kernel : ∀ v : (B o).ker, ‖(v:S)‖ ≤ (inc a:ℝ)*‖c.coordinates v‖)
    (reader : ∀ v : S, ‖c.coordinates v‖ ≤ (coord a:ℝ)*‖v‖) (lift : ‖R‖ ≤ right a) :
    ∀ s : S, finiteMaterialKernelAnchor inc coord right*‖s‖ ≤ ‖c.coordinates s‖+‖B o s‖ := by
  classical
  have sum (p : I → ℝ≥0) : p a ≤ ∑ x,p x :=
    Finset.single_le_sum (f := p) (fun _ _ ↦ bot_le) (Finset.mem_univ a)
  exact kernelAnchor_of_model_prices c o _ _ _ R inverse
    (fun v ↦ (kernel v).trans (mul_le_mul_of_nonneg_right (show (inc a:ℝ) ≤ ((∑ x,inc x:ℝ≥0):ℝ) from sum _) (norm_nonneg _)))
    (fun v ↦ (reader v).trans (mul_le_mul_of_nonneg_right (show (coord a:ℝ) ≤ ((∑ x,coord x:ℝ≥0):ℝ) from sum _) (norm_nonneg _)))
    (lift.trans (show (right a:ℝ) ≤ ((∑ x,right x:ℝ≥0):ℝ) from sum _))

end Anchor

section Material
variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Q" => E q
local notation "Row" => κ →₀ ℤ
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Word" => MixedIntegerWord κ «ι» S F n q
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ

/-- Only the row's first derivative and the finitely many phase Hessians
enter the determinant guard. Enlarge their already paid scaled prices
by one before taking the open neighborhood. The bound on the sum of
all row derivatives receives one unit of slack in total. -/
theorem exists_material_anchor_jet_buffer {O Z K : Set X} (openO : IsOpen O) (seen : Z ⊆ O)
    (compact : IsCompact K) (body : K ⊆ Z) (label : Row) (φ : κ → X → ℝ) (row : Fin q → X → Form)
    (φreg : ∀ l ∈ label.support, ContDiffOn ℝ ∞ (φ l) O) (rreg : ∀ a, ContDiffOn ℝ ∞ (row a) O)
    {ell Δ P₁ R₁ : ℝ} (he : 0 < ell) (hd : 0 < Δ)
    (ph : ∀ x ∈ Z, ∀ l ∈ label.support, ell*‖iteratedFDeriv ℝ 2 (φ l) x‖ ≤ P₁*Δ)
    (rows : ∀ x ∈ Z, (∑ a, ell*‖iteratedFDeriv ℝ 1 (row a) x‖) ≤ R₁*Δ) :
    ∃ (U : Set X) (δ : ℝ), IsOpen U ∧ Z ⊆ U ∧ U ⊆ O ∧ 0 < δ ∧ thickening δ K ⊆ U ∧
      ∀ x ∈ U, (∀ l ∈ label.support, ‖iteratedFDeriv ℝ 2 (φ l) x‖ ≤ (P₁+1)*Δ/ell) ∧
        (∑ a, ‖iteratedFDeriv ℝ 1 (row a) x‖) ≤ (R₁+1)*Δ/ell := by
  classical
  let good : Set X := {x | x ∈ O ∧
    (∀ l ∈ label.support, ‖iteratedFDeriv ℝ 2 (φ l) x‖ ≤ (P₁+1)*Δ/ell) ∧
    (∑ a, ‖iteratedFDeriv ℝ 1 (row a) x‖) ≤ (R₁+1)*Δ/ell}
  have keep : Z ⊆ interior good := by
    intro x hx
    have nb := openO.mem_nhds (seen hx)
    have phase (l : {a // a ∈ label.support}) :
        ∀ᶠ y in 𝓝 x, ‖iteratedFDeriv ℝ 2 (φ l.val) y‖ ≤ (P₁+1)*Δ/ell := by
      have hc := ContinuousOn.continuousOn_iteratedFDeriv (φreg l.val l.property) openO (by simp : (2:ℕ∞ω) ≤ ∞)
      have margin : ‖iteratedFDeriv ℝ 2 (φ l.val) x‖ < (P₁+1)*Δ/ell := by
        apply (lt_div_iff₀ he).mpr
        nlinarith only [ph x hx l.val l.property,hd]
      exact ((hc.continuousAt nb).norm.tendsto.eventually_lt_const margin).mono fun _ h ↦ h.le
    have partialSum (s : Finset (Fin q)) :
        ContinuousAt (fun y ↦ ∑ a ∈ s, ‖iteratedFDeriv ℝ 1 (row a) y‖) x := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuousAt_const : ContinuousAt (fun _ : X ↦ (0:ℝ)) x)
      | insert a t ha ih =>
        simp only [Finset.sum_insert ha]
        exact (((ContinuousOn.continuousOn_iteratedFDeriv (rreg a) openO
          (by simp : (1:ℕ∞ω) ≤ ∞)).continuousAt nb).norm).add ih
    have sumc := partialSum Finset.univ
    have rowMargin : (∑ a, ‖iteratedFDeriv ℝ 1 (row a) x‖) < (R₁+1)*Δ/ell := by
      apply (lt_div_iff₀ he).mpr
      have paid := rows x hx
      rw [← Finset.mul_sum] at paid
      nlinarith only [paid,hd]
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [nb,eventually_all.mpr phase,sumc.tendsto.eventually_lt_const rowMargin] with y hy hp hr
    exact ⟨hy,fun l hl ↦ hp ⟨l,hl⟩,hr.le⟩
  obtain ⟨δ,hδ,pad⟩ := compact.exists_thickening_subset_open isOpen_interior (body.trans keep)
  exact ⟨interior good,δ,isOpen_interior,keep,fun y hy ↦ (interior_subset hy).1,hδ,pad,
    fun y hy ↦ (interior_subset hy).2⟩

/-- The price per unit displacement comes from the operator bound for
the actual normalized shape rows. The purchased row budget is read on
a convex ball inside the open neighborhood just constructed. -/
def materialKernelDriftFactor (j : S ≃ₗ[ℝ] SymmetricSquare X) : ℝ :=
  (exists_physical_shape_row_lipschitz_price j).choose

theorem materialKernelDriftFactor_pos (j : S ≃ₗ[ℝ] SymmetricSquare X) : 0 < materialKernelDriftFactor j :=
  (exists_physical_shape_row_lipschitz_price j).choose_spec.1

theorem physicalMaterialShapeRow_anchor_drift (j : S ≃ₗ[ℝ] SymmetricSquare X) {μ : ℝ} {G : X → Y}
    {frame : X → Q →L[ℝ] Y} {strength : X → Q →L[ℝ] Q} {O Z : Set X}
    {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N : ℕ}
    (geo : PhysicalSourceRowGeometry j μ G frame strength O Z ell Δ N cG G₀ R₀ R_B F₀ E₀)
    (o : X) (r : ℝ) (inside : ball o r ⊆ O) (R₁ : ℝ≥0)
    (price : ∀ y ∈ ball o r, (∑ a : Fin q, ‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow μ G (physicalShapeColumns frame strength a)) y‖) ≤ (R₁:ℝ)) :
    let B := physicalMaterialShapeRow j μ G frame strength
    ∀ y ∈ ball o r, ‖B y-B o‖ ≤ materialKernelDriftFactor j*(R₁:ℝ)*r := by
  intro B y hy
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.mp hy)
  have bound := (exists_physical_shape_row_lipschitz_price j).choose_spec.2 q (criticalDim n) μ G frame strength
    B (ball o r) isOpen_ball (convex_ball o r) (fun z hz ↦ geo.reading z (inside hz))
    (fun a ↦ (geo.components a).mono inside) R₁ price
  exact (bound.2 o (mem_ball_self hr) y hy).trans (mul_le_mul_of_nonneg_left
    (by simpa only [dist_eq_norm] using (mem_ball.mp hy).le) (mul_nonneg (materialKernelDriftFactor_pos j).le R₁.2))

/-- Purchase the uniform determinant and angular prices at the worst
column size 2 U / gamma. A later drift no larger than gamma/2 is
absorbed before applying the center margin. -/
def kernelColumnPrice (u : Module.Basis J ℝ F) (γ : {x : ℝ // 0 < x}) : ℝ≥0 :=
  ⟨2*(∑ a,‖u a‖)/(γ:ℝ),div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) γ.2.le⟩

def materialPencilColumnCost (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) : ℝ :=
  ‖contractionKernelCovectorOperator j.toLinearMap‖*∑ l,‖β l‖

def materialPencilDetPrice (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (u : Module.Basis J ℝ F) (γ : {x : ℝ // 0 < x}) (Qbar : ℝ≥0) : ℝ≥0 :=
  (mixed_carrier_determinant_prices_of_kernel_columns j β u (kernelColumnPrice u γ) (kernelColumnPrice u γ).2 Qbar).choose

theorem materialKernelChart_minor («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (γ : {x : ℝ // 0 < x}) (Qbar : ℝ≥0) (o : X) (r ε H₂ Δ w : ℝ)
    (hε : 0 ≤ ε) (small : ε ≤ (γ:ℝ)/2) (hH : 0 ≤ H₂) (hd : 0 < Δ) (hw : 0 < w)
    (inChart : ball o r ⊆ «D».kernel.domain)
    (anchor : o ∈ ball o r → ∀ s : S, (γ:ℝ)*‖s‖ ≤ ‖«D».kernel.coordinates s‖+‖«D».B o s‖)
    (drift : ∀ y ∈ ball o r, ‖«D».B y-«D».B o‖ ≤ ε)
    (fast : ∀ l ∈ «D».label.support, w ≤ «D».wavelength l) (mass : (∑ l ∈ «D».label.support, |(«D».label l:ℝ)|) ≤ 4)
    (phase : ∀ l ∈ «D».label.support, ContDiffOn ℝ ∞ («D».phase l) (ball o r))
    (hess : ∀ x ∈ ball o r, ∀ l ∈ «D».label.support, ‖iteratedFDeriv ℝ 2 («D».phase l) x‖ ≤ H₂)
    (ξ₀ : StrongDual ℝ X) (e₀ : ℝ) :
    let V := kernelColumnPrice u γ
    let t := materialPencilColumnCost j β
    let det := materialPencilDetPrice j β u γ Qbar
    let q₀ := Complex.ofRealCLM.comp ξ₀
    let L := det*Real.toNNReal (t*(V:ℝ))
    let driftCost := (det:ℝ)*t*(Qbar:ℝ)*(ε*(V:ℝ)/(γ:ℝ))
    let radius := e₀+4*H₂*r
    let a := fun x : X ↦ Complex.exp (Complex.I*((∑ l ∈ «D».label.support,
      («D».label l:ℝ)*«D».phase l x/«D».wavelength l : ℝ):ℂ))
    let κ₀ := fun x ↦ (-Complex.I*(w:ℂ)*(a x)⁻¹) • fderiv ℝ a x
    let mat := fun x (v : X →L[ℝ] ℂ) ↦ (fun k l ↦ coordinatePencilOperator j (Complex.reCLM.comp v)
      («D».kernel.inclusion x) (β l) (u k) : Matrix J J ℝ)
    ‖q₀‖ + max 0 radius ≤ (Qbar:ℝ) → dist (κ₀ o) q₀ ≤ e₀ →
    Δ+driftCost+(L:ℝ)*radius ≤ |Matrix.det (mat o q₀)| →
    (∀ x ∈ ball o r, ∀ k, ‖«D».kernel.inclusion x (u k)‖ ≤ (V:ℝ)) ∧
      ∀ x ∈ ball o r, Δ ≤ «D».kernelDet j β u w x := by
  intro V t det q₀ L driftCost radius a κ₀ mat cap center reserve
  let U := ∑ l, ‖u l‖
  have pos : 0 < (γ:ℝ)-ε := by linarith only [small,γ.property]
  have lower := mixed_carrier_kernel_columns_of_row_drift «D».kernel u o r inChart γ ε γ.2 hε
    (sub_pos.mp pos) anchor drift
  have upper : U/((γ:ℝ)-ε) ≤ V := by
    change U/((γ:ℝ)-ε) ≤ 2*U/(γ:ℝ)
    apply (div_le_div_iff₀ pos γ.2).2
    nlinarith only [mul_nonneg (show 0 ≤ U from Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (show 0 ≤ (γ:ℝ)-2*ε by linarith only [small])]
  have values (x : X) (hx : x ∈ ball o r) (k : J) : ‖«D».kernel.inclusion x (u k)‖ ≤ V :=
    (lower.1 x hx k).trans upper
  have nonneg : 0 ≤ ε*(V:ℝ)/(γ:ℝ) := div_nonneg (mul_nonneg hε V.2) γ.2.le
  let diff : ℝ≥0 := ⟨ε*(V:ℝ)/(γ:ℝ),nonneg⟩
  have motion (x : X) (hx : x ∈ ball o r) (k : J) : ‖«D».kernel.inclusion x (u k)-«D».kernel.inclusion o (u k)‖ ≤ (diff:ℝ) :=
    (lower.2 x hx k).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left upper hε) γ.2.le)
  have paid := (mixed_carrier_determinant_prices_of_kernel_columns j β u V V.2 Qbar).choose_spec.2
    diff o r «D».kernel.inclusion q₀ radius cap values motion
  have guard := mixed_carrier_nominal_gap_on_open_ball «D».kernel j β u o r inChart «D».label «D».phase «D».wavelength
    hw hH hd fast mass phase hess ξ₀ L e₀ driftCost center paid.1 paid.2 reserve
  have matchPencil := (mixed_carrier_actual_pencil_coordinate «D».kernel j β u «D».label «D».phase «D».wavelength hw fast).2.2
  refine ⟨values,?_⟩
  intro x hx
  have read := matchPencil x (inChart hx) (fun l hl ↦
    (contDiffOn_infty.mp (phase l hl) 2).contDiffAt (isOpen_ball.mem_nhds hx))
  exact (guard x hx).trans_eq (congrArg (fun M : Matrix J J ℝ ↦ |M.det|) read.2)

end Material

section Terminal
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {n q : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Q" => E q
private abbrev pkabMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev pkabMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev pkabMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)
private abbrev pkabMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
attribute [local instance 2300] pkabMapNorm pkabMapSeminorm pkabMapSpace pkabMapOpNorm
@[reducible] private local instance pkabDualNorm : NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance pkabDualSpace : NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance pkabFormNorm : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance pkabFormSpace : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance pkabLinNorm : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
@[reducible] private local instance pkabLinSpace : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
@[reducible] private local instance pkabHessNorm : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance pkabHessSpace : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance

private theorem pkab_op_half {U V' : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {L A : U →L[ℝ] V'} {α : ℝ}
    (paid : ∀ u, α*‖u‖ ≤ ‖L u‖) (hnear : ‖L-A‖ ≤ α/2) (u : U) : (α/2)*‖u‖ ≤ ‖A u‖ := by
  have gap := ((L-A).le_opNorm u).trans (mul_le_mul_of_nonneg_right hnear (norm_nonneg _))
  have tri := norm_add_le ((L-A) u) (A u)
  rw [ContinuousLinearMap.sub_apply] at gap
  rw [ContinuousLinearMap.sub_apply,sub_add_cancel] at tri
  linarith only [paid u,gap,tri]

private theorem pkab_ev_jet {I' E' : Type*} [Fintype I'] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {O : Set X} (op : IsOpen O) {y₀ : X} (hy₀ : y₀ ∈ O) (wt : ℕ → ℝ) (P : ℝ)
    (h : I' → X → E') (hreg : ∀ i, ContDiffOn ℝ ∞ (h i) O)
    (hpaid : ∀ i k, k ≤ 1 → wt k*‖iteratedFDeriv ℝ k (h i) y₀‖ ≤ P) :
    ∀ᶠ y in 𝓝 y₀, ∀ i k, k ≤ 1 → wt k*‖iteratedFDeriv ℝ k (h i) y‖ ≤ P+1 := by
  have each (i : I') (j : Fin 2) :
      ∀ᶠ y in 𝓝 y₀, wt j.val*‖iteratedFDeriv ℝ j.val (h i) y‖ < P+1 := by
    have hj := ContinuousOn.continuousOn_iteratedFDeriv (hreg i) op (by simp : (j.val : ℕ∞ω) ≤ ∞)
    have hc : ContinuousAt (fun y ↦ wt j.val*‖iteratedFDeriv ℝ j.val (h i) y‖) y₀ :=
      continuousAt_const.mul (hj.continuousAt (op.mem_nhds hy₀)).norm
    exact hc.tendsto.eventually_lt_const ((hpaid i j.val (by omega)).trans_lt (lt_add_one _))
  have all := eventually_all.mpr (fun i : I' ↦ eventually_all.mpr (each i))
  filter_upwards [all] with y hy
  exact fun i k hk ↦ (hy i ⟨k,by omega⟩).le

/-- Evaluate the existing transport estimate on the same comparison
at auxiliary price parameters ell=b and Delta=b. The first derivative
then loses no scale at all. The physical carrier continues to use its
own wavelength and its own determinant throughout the inverse. -/
theorem exists_terminal_material_row_drift_price (B a Hf Hu F₀ E₀ V Rold : ℝ)
    (ha : 0 < a) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ R₁ : ℝ≥0, ∀ (b μ : ℝ), 0 < b → b ≤ 1 → 0 < μ → μ ≤ 1 →
      ∀ (O Z : Set X), IsOpen O → Z ⊆ O → ∀ f fbar : X → Y,
      let v := μ⁻¹ • (fbar-f)
      ContDiffOn ℝ ∞ f O → ContDiffOn ℝ ∞ v O →
      (∀ x ∈ Z, fderiv ℝ f x ∈ FirstJetClass.firstJets B a) →
      (∀ x ∈ Z, ‖fderiv ℝ v x‖ ≤ a/48) →
      ∀ (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q),
      ContDiffOn ℝ ∞ frame O → ContDiffOn ℝ ∞ strength O →
      (∀ x ∈ O, ∀ t, frame x (strength x t) ∈ firstJetNormal (fderiv ℝ f x)) →
      (∀ k ≤ 1, ∀ x ∈ Z, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian f) x‖ ≤ Hf ∧
        b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian v) x‖ ≤ Hu ∧
        b^(k-1)*‖iteratedFDeriv ℝ k frame x‖ ≤ F₀ ∧ b^(k-1)*‖iteratedFDeriv ℝ k strength x‖ ≤ E₀) →
      let ν := physicalShapeColumns frame strength
      (∀ l k, k ≤ 1 → ∀ x ∈ Z, b^(k-1)*‖iteratedFDeriv ℝ k (ν l) x‖ ≤ V ∧
        b^(k-1)*‖iteratedFDeriv ℝ k (normalizedNormalShapeRow μ f (ν l)) x‖ ≤ Rold) →
      let actual := carrierTransportedFrame f fbar frame
      ∀ x ∈ Z, (∑ l : Fin q, ‖iteratedFDeriv ℝ 1
        (normalizedNormalShapeRow μ fbar (physicalShapeColumns actual strength l)) x‖) ≤ (R₁:ℝ) := by
  classical
  obtain ⟨R,hR,priceRows⟩ := exists_carrier_transported_row_price (n := n) 1 (B+1) (a/2) (Hf+1) (Hu+1)
    (half_pos ha) (fun _ : Fin q ↦ V+1) (fun _ ↦ Rold+1)
  refine ⟨⟨R,hR⟩,?_⟩
  intro b μ hb small positive unit O Z op sample f fbar v smooth vSmooth first low frame strength rf re normal
    jets ν old actual x hx
  let wt := fun k : ℕ ↦ b^(k-1)
  let g := fderiv ℝ f
  let d := fderiv ℝ v
  have rg := smooth.fderiv_of_isOpen op (m := ∞) (by simp)
  have rd := vSmooth.fderiv_of_isOpen op (m := ∞) (by simp)
  have hessF : ContDiffOn ℝ ∞ (ShapeResponse.rawHessian f) O := rg.fderiv_of_isOpen op (m := ∞) (by simp)
  have hessV : ContDiffOn ℝ ∞ (ShapeResponse.rawHessian v) O := rd.fderiv_of_isOpen op (m := ∞) (by simp)
  have smoothν (i : Fin q) : ContDiffOn ℝ ∞ (ν i) O := rf.clm_apply (re.clm_apply contDiffOn_const)
  have smoothRow := terminalSource_components op μ f frame strength smooth rf re normal

  let good : Set X := {y | y ∈ O ∧ g y ∈ FirstJetClass.firstJets (B+1) (a/2) ∧ ‖d y‖ ≤ (a/2)/12 ∧
    (∀ k ≤ 1, wt k*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian f) y‖ ≤ Hf+1 ∧
      wt k*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian v) y‖ ≤ Hu+1) ∧
    ∀ i k, k ≤ 1 → wt k*‖iteratedFDeriv ℝ k (ν i) y‖ ≤ V+1 ∧
      wt k*‖iteratedFDeriv ℝ k (normalizedNormalShapeRow μ f (ν i)) y‖ ≤ Rold+1}
  have keep : Z ⊆ interior good := by
    intro z hz
    have mem := sample hz
    have nb := op.mem_nhds mem
    have gc : ContinuousAt g z := rg.continuousOn.continuousAt nb
    have dv : ContinuousAt d z := rd.continuousOn.continuousAt nb
    have upper := gc.norm.tendsto.eventually_lt_const ((first z hz).1.trans_lt (lt_add_one _))
    have hlow := (continuousAt_const.sub gc).norm.tendsto.eventually_lt_const
      (show ‖g z-g z‖ < a/2 by simpa only [sub_self,norm_zero] using half_pos ha)
    have vs := dv.norm.tendsto.eventually_lt_const (show ‖d z‖ < (a/2)/12 from (low z hz).trans_lt (by linarith))
    have localJet {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (h : X → E') (hreg : ContDiffOn ℝ ∞ h O)
        (P : ℝ) (pay : ∀ k ≤ 1, wt k*‖iteratedFDeriv ℝ k h z‖ ≤ P) :
        ∀ᶠ y in 𝓝 z, ∀ k ≤ 1, wt k*‖iteratedFDeriv ℝ k h y‖ ≤ P+1 :=
      (pkab_ev_jet op mem wt P (fun _ : Unit ↦ h) (fun _ ↦ hreg)
        (fun _ ↦ pay)).mono (fun _ h' ↦ h' ())
    have h₁ := localJet _ hessF Hf (fun k hk ↦ (jets k hk z hz).1)
    have h₂ := localJet _ hessV Hu (fun k hk ↦ (jets k hk z hz).2.1)
    have h₅ := pkab_ev_jet op mem wt V ν smoothν (fun i k hk ↦ (old i k hk z hz).1)
    have h₆ := pkab_ev_jet op mem wt Rold _ smoothRow (fun i k hk ↦ (old i k hk z hz).2)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [nb,upper,hlow,vs,h₁,h₂,h₅,h₆] with y hy hbu hbl hbs a₁ a₂ a₅ a₆
    exact ⟨hy,⟨hbu.le,pkab_op_half (first z hz).2 hbl.le⟩,hbs.le,
      fun k hk ↦ ⟨a₁ k hk,a₂ k hk⟩,fun i k hk ↦ ⟨a₅ i k hk,a₆ i k hk⟩⟩
  let U := interior good
  have load (y : X) (hy : y ∈ U) : y ∈ good := interior_subset hy
  have inside : U ⊆ O := fun y hy ↦ (load y hy).1
  have rows := priceRows b b b μ hb small hb.le le_rfl le_rfl positive unit U Z isOpen_interior keep
    f fbar (smooth.mono inside) (vSmooth.mono inside) (fun y hy ↦ (load y hy).2.1)
    (fun y hy ↦ (load y hy).2.2.1) frame strength (fun i ↦ (smoothν i).mono inside)
    (fun i y hy ↦ normal y (inside hy) _) (fun k hk y hy ↦ (load y hy).2.2.2.1 k hk)
    (fun i k hk y hy ↦ (load y hy).2.2.2.2 i k hk)
  have bound := rows 1 le_rfl le_rfl x hx
  simp only [pow_one,← Finset.mul_sum] at bound
  by_contra! bad
  exact (not_lt_of_ge (bound.trans_eq (mul_comm R b))) (mul_lt_mul_of_pos_left bad hb)

end Terminal

section Output
variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Fintype «ι»] [DecidableEq «ι»] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M] [T2Space M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Q" => E q
local notation "Row" => κ →₀ ℤ
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Word" => MixedIntegerWord κ «ι» S F n q
local notation "Pos" => {r : ℝ // 0 < r}

/-- The fixed original atlas radius, before the new kernel buffers,
already provides a true observation collar around each native grid
mask. This supplies observations on any ball known to sit in this
collar without changing the compact source set. -/
theorem physicalGridSourceBody_observation_collar (L : Site) (o : «ι» → X) (b : Pos) (i : «ι») (m : Fin n → ℤ) :
    let K := physicalGridSourceBody L.atlas L.center L.scale o b i m
    thickening L.atlas.radius K ⊆ L.obs i := by
  intro K y hy
  obtain ⟨z,⟨x,hx,rfl⟩,hnear⟩ := mem_thickening_iff.mp hy
  apply L.atlas.native_window_subset_cutoff L.center L.scale L.smallScale i
  apply subset_closure
  exact mem_thickening_iff.mpr ⟨(L.chart i) x,⟨x,physicalGridMask_tsupport L.atlas L.center L.scale o b i m hx,rfl⟩,hnear⟩

/-- The material phase Hessian can be purchased without a power of
the wavelength: the covector acts on the actual atlas transition.
Only active letters and points of the preregistered sampling set are
used. -/
theorem actual_material_anchor_phase_hessians (L : Site) (B : TransferBlock)
    (paid : CorrectionSourceObservation L.atlas B 1) (i : «ι») (label : Row) (Z : Set X) (seen : Z ⊆ L.obs i)
    (src : κ → «ι») (ξ : κ → StrongDual ℝ X) (offset : κ → ℝ) (price : ℝ≥0)
    (cov : ∀ l ∈ label.support, ‖ξ l‖ ≤ price)
    (active : ∀ x ∈ Z, ∀ l ∈ label.support, src l ∈ L.atlas.part.fintsupport ((L.chart i).symm x))
    (actual : ∀ x ∈ Z, ∀ l ∈ label.support, L.phase i l =ᶠ[𝓝 x]
      materialAffinePhase L.atlas L.center L.scale (src l) (ξ l) (offset l) ∘ ((L.chart i).symm : X → M)) :
    ∀ x ∈ Z, ∀ l ∈ label.support, ‖iteratedFDeriv ℝ 2 (L.phase i l) x‖ ≤ (price:ℝ)*(B.transitionPrice:ℝ)^2 := by
  intro x hx l hl
  have bound := paid.affine_phase_jets L.center L.scale L.smallScale i x (seen hx)
    (src l) (active x hx l hl) (ξ l) (offset l)
  rw [((actual x hx l hl).iteratedFDeriv ℝ 2).eq_of_nhds]
  exact ((bound.2 2 (by decide) (by decide)).2).trans (mul_le_mul_of_nonneg_right (cov l hl) (sq_nonneg _))

/-- Select the orthonormal identification with the fixed Euclidean
material model by rank-nullity. Its norm does not depend on the center. -/
def physicalKernelEuclideanRead (B : S →L[ℝ] Q) (onto : Surjective B) :
    B.ker ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ S-Module.finrank ℝ Q)) := by
  have dim : Module.finrank ℝ B.ker = Module.finrank ℝ S-Module.finrank ℝ Q := by
    simpa only [KernelAtlasModel,Module.finrank_fin_fun] using (kernelAtlasModel_finrank B onto).symm
  exact ((stdOrthonormalBasis ℝ B.ker).reindex (finCongr dim)).repr

/-- Elect the actual TB10 chart on the entire solving ball before
measuring its spectrum. The Riesz lift, its price and the drift come
from the same physical comparison. -/
theorem PhysicalSourceRowGeometry.exists_normalized_anchor
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ : ℝ} {G : X → Y} {frame : X → Q →L[ℝ] Y}
    {strength : X → Q →L[ℝ] Q} {O Z : Set X} {ell Δ cG G₀ R₀ F₀ E₀ : ℝ} {N : ℕ} (right : ℝ≥0)
    (geo : PhysicalSourceRowGeometry j μ G frame strength O Z ell Δ N cG G₀ R₀ right F₀ E₀)
    (o : X) (seen : o ∈ Z) (r : ℝ) (positive : 0 < r) (inside : ball o r ⊆ O) (R₁ : ℝ≥0)
    (rows : ∀ y ∈ ball o r, (∑ a : Fin q, ‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow μ G (physicalShapeColumns frame strength a)) y‖) ≤ R₁) :
    let B := physicalMaterialShapeRow j μ G frame strength
    let ε := materialKernelDriftFactor j*(R₁:ℝ)*r
    let γ := 1/max 1 (right:ℝ)
    (right:ℝ)*ε < 1 → ∀ e : (B o).ker ≃ₗᵢ[ℝ] F,
    ∃ c : KernelAtlasChart B F o, c.domain = ball o r ∧
      c.coordinates = e.toContinuousLinearEquiv.toContinuousLinearMap.comp (B o).ker.orthogonalProjectionOnto ∧
      c.inclusion o = (B o).ker.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∧
      (∀ s : S, γ*‖s‖ ≤ ‖c.coordinates s‖+‖B o s‖) ∧ ∀ y ∈ ball o r, ‖B y-B o‖ ≤ ε := by
  intro B ε γ small e
  have member : o ∈ ball o r := mem_ball_self positive
  have onto := geo.onto o (inside member)
  let lift := metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (B o)
  have rightInv : RightInverse lift (B o) :=
    metricRowRightInverse_rightInverse _ (fun v hv ↦ real_inner_self_pos.mpr hv) _ onto
  have drift := physicalMaterialShapeRow_anchor_drift j geo o r inside R₁ rows
  obtain ⟨c,eq,coord,inc,_,anchor⟩ := exists_normalized_kernel_chart_of_row_drift right ε small B isOpen_ball o
    member (geo.rowSmooth.mono inside) lift rightInv (geo.inverse o seen) drift e
  exact ⟨c,eq,coord,inc,anchor,drift⟩

/-- Exact nominal condition read in the specified kernel chart. The two
angular arguments are the actual exponential logarithmic derivative
and the physical nominal covector. -/
def MixedIntegerWord.materialKernelNominal («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F) (γ : Pos) (Qbar : ℝ≥0)
    (o : X) (r ε H₂ Δ w : ℝ) (ξ₀ : StrongDual ℝ X) (e₀ : ℝ) : Prop :=
  let V := kernelColumnPrice u γ
  let t := materialPencilColumnCost j β
  let det := materialPencilDetPrice j β u γ Qbar
  let q₀ := Complex.ofRealCLM.comp ξ₀
  let L := det*Real.toNNReal (t*(V:ℝ))
  let radius := e₀+4*H₂*r
  let a := fun x : X ↦ Complex.exp (Complex.I*((∑ l ∈ «D».label.support,
    («D».label l:ℝ)*«D».phase l x/«D».wavelength l : ℝ):ℂ))
  let realCarrier := (-Complex.I*(w:ℂ)*(a o)⁻¹) • fderiv ℝ a o
  let mat : Matrix J J ℝ := fun k l ↦ coordinatePencilOperator j (Complex.reCLM.comp q₀)
    («D».kernel.inclusion o) (β l) (u k)
  ‖q₀‖+max 0 radius ≤ (Qbar:ℝ) ∧ dist realCarrier q₀ ≤ e₀ ∧
    Δ+(det:ℝ)*t*(Qbar:ℝ)*(ε*(V:ℝ)/(γ:ℝ))+(L:ℝ)*radius ≤ |mat.det|

/-- A fixed geometric fraction pays simultaneously for row motion,
frame motion, and the angular radius. A margin of twice the requested
determinant suffices after these costs. The radius and center error can
both be realized after the fraction has been elected. -/
theorem exists_material_kernel_radius_fraction (γ : Pos) (row frame angle hess : ℝ≥0) :
    ∃ κ : Pos, (κ:ℝ) ≤ 1 ∧ ∀ Δ r e : ℝ, 0 < Δ → Δ ≤ 1 → 0 ≤ r → r ≤ (κ:ℝ)*Δ →
      e ≤ (κ:ℝ)*Δ →
      (row:ℝ)*r ≤ (γ:ℝ)/2 ∧ e+4*(hess:ℝ)*r ≤ 1 ∧
        (frame:ℝ)*r+(angle:ℝ)*(e+4*(hess:ℝ)*r) ≤ Δ := by
  let A := 1+4*(hess:ℝ)
  let T := 1+(row:ℝ)+(frame:ℝ)+(angle:ℝ)*A+A
  let margin := min 1 ((γ:ℝ)/2)
  have posA : 0 < A := by dsimp [A]; positivity
  have posT : 0 < T := by dsimp [T]; positivity
  have hm : 0 < margin := lt_min zero_lt_one (half_pos γ.2)
  let κ : Pos := ⟨margin/T,div_pos hm posT⟩
  have budget : T*(κ:ℝ) = margin := by
    change T*(margin/T) = margin
    field_simp [posT.ne']
  have ma : margin ≤ 1 := min_le_left _ _
  have mg : margin ≤ (γ:ℝ)/2 := min_le_right _ _
  have ta : 0 ≤ (angle:ℝ)*A := mul_nonneg angle.2 posA.le
  have one : 1 ≤ T := by dsimp [T]; linarith only [row.2,frame.2,ta,posA.le]
  have hκle : (κ:ℝ) ≤ T*(κ:ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right one κ.2.le
  refine ⟨κ, hκle.trans (budget.le.trans ma), ?_⟩
  intro Δ r e hd h1 hr rb eb
  have rd : (κ:ℝ)*Δ ≤ κ := (mul_le_mul_of_nonneg_left h1 κ.2.le).trans_eq (mul_one _)
  have arg : e+4*(hess:ℝ)*r ≤ A*((κ:ℝ)*Δ) := by
    apply (add_le_add eb (mul_le_mul_of_nonneg_left rb (by positivity : 0 ≤ 4*(hess:ℝ)))).trans_eq
    dsimp [A]
    ring
  have p (C : ℝ) (le : C ≤ T) : C*(κ:ℝ) ≤ margin :=
    (mul_le_mul_of_nonneg_right le κ.2.le).trans_eq budget
  have c₁ : (row:ℝ) ≤ T := by dsimp [T]; linarith only [frame.2,ta,posA.le]
  have c₂ : A ≤ T := by dsimp [T]; linarith only [row.2,frame.2,ta]
  have c₃ : (frame:ℝ)+(angle:ℝ)*A ≤ T := by dsimp [T]; linarith only [row.2,posA.le]
  refine ⟨(mul_le_mul_of_nonneg_left (rb.trans rd) row.2).trans ((p _ c₁).trans mg),
    arg.trans ((mul_le_mul_of_nonneg_left rd posA.le).trans ((p _ c₂).trans ma)),?_⟩
  calc
    (frame:ℝ)*r+(angle:ℝ)*(e+4*(hess:ℝ)*r) ≤
      (frame:ℝ)*((κ:ℝ)*Δ)+(angle:ℝ)*(A*((κ:ℝ)*Δ)) :=
        add_le_add (mul_le_mul_of_nonneg_left rb frame.2) (mul_le_mul_of_nonneg_left arg angle.2)
    _ = (((frame:ℝ)+(angle:ℝ)*A)*(κ:ℝ))*Δ := by ring
    _ ≤ 1*Δ := mul_le_mul_of_nonneg_right ((p _ c₃).trans ma) hd.le
    _ = Δ := one_mul _

/-- Make a physical material patch with the normalized graph being used
for this particular nominal center. Its seed samples and outer body are
the original closed support of the grid mask. -/
def materialKernelPatch (L : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X) (i : «ι»)
    (o : X) (exponent Δ : ℝ) (O K : Set X) (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q)
    (c : KernelAtlasChart (physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart i).symm : X → M)) frame strength) F o) :
    MaterialWordPatch L j i F q :=
  { exponent := exponent, determinant := Δ, domain := O, samples := K, body := K,
      frame := frame, strength := strength, center := o, kernel := c }

/-- The observed first normal-row price and phase Hessians give a
finite-jet open buffer. On a guarded ball within it the TB10 chart,
its kernel-column price and the minor are generated together. The only
spectral input is the preselected nominal margin for this same chart.
The operator price R' is fixed before the chart and the material center. -/
theorem exists_kernel_measured_window (L : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X) (i : «ι»)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) (O : Set X)
    (oGrid : «ι» → X) (mesh : Pos) (index : Fin n → ℤ) (exponent Δ : ℝ)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (R : MixedInverseRates) (Qbar R₁ H₂ : ℝ≥0) (N : ℕ) (label : Row)
    (Z : Set X) (op : IsOpen O) (sample : Z ⊆ O)
    (contains : physicalGridSourceBody L.atlas L.center L.scale oGrid mesh i index ⊆ Z)
    (hd : 0 < Δ) (h₁ : Δ ≤ 1) (phase : ∀ l ∈ label.support, ContDiffOn ℝ ∞ (L.phase i l) O)
    (first : ∀ x ∈ Z, ∀ l ∈ label.support, ‖fderiv ℝ (L.phase i l) x‖ ≤ R.phase)
    (hess : ∀ x ∈ Z, ∀ l ∈ label.support, ‖iteratedFDeriv ℝ 2 (L.phase i l) x‖ ≤ H₂)
    (mass : (∑ l ∈ label.support, |(label l:ℝ)|) ≤ 4) :
    let w := L.amplitude^exponent
    let ell := Real.sqrt w
    let γ : Pos := ⟨1/max 1 (R.rightInverse:ℝ),one_div_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))⟩
    let R' := {R with kernel := kernelColumnPrice u γ}
    let K := physicalGridSourceBody L.atlas L.center L.scale oGrid mesh i index
    let map := L.G ∘ ((L.chart i).symm : X → M)
    let B := physicalMaterialShapeRow j L.slope map frame strength
    let row := fun l ↦ normalizedNormalShapeRow L.slope map (physicalShapeColumns frame strength l)
    (∀ x ∈ Z, (∑ l : Fin q, ‖iteratedFDeriv ℝ 1 (row l) x‖) ≤ R₁) →
    (∀ l ∈ label.support, w ≤ L.wavelength i l) →
    (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, ∀ l ∈ label.support,
      ell^k*‖iteratedFDeriv ℝ (k+1) (L.phase i l) x‖ ≤ (R.phaseJet:ℝ)*Δ) →
    PhysicalSourceRowGeometry j L.slope map frame strength O Z ell (Δ/2) N
      R.immersion R.position (2*(R.shapeJet:ℝ)) R.rightInverse R.frame R.strength →
    ∃ (U : Set X) (pad : ℝ), IsOpen U ∧ Z ⊆ U ∧ U ⊆ O ∧ 0 < pad ∧ thickening pad K ⊆ U ∧
      ∀ (o : X) (r : ℝ), o ∈ Z → 0 < r → K ⊆ ball o r → ball o r ⊆ U →
      let ε := materialKernelDriftFactor j*((R₁:ℝ)+1)*r
      ε ≤ (γ:ℝ)/2 → ∀ e : (B o).ker ≃ₗᵢ[ℝ] F,
      ∃ c : KernelAtlasChart B F o, c.domain = ball o r ∧
        c.inclusion o = (B o).ker.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∧
        let P := materialKernelPatch L j i o exponent Δ O K frame strength c
        ∀ (ξ₀ : StrongDual ℝ X) (e₀ : ℝ),
          (P.cell label O).materialKernelNominal j β u γ Qbar o r ε ((H₂:ℝ)+1) Δ w ξ₀ e₀ →
          P.Measured β u R' N label := by
  intro w ell γ R' K map B row rjet fast high geo
  have compact := (physicalGridSourceBody_spec L.atlas L.center L.scale oGrid mesh i index L.smallScale).1
  obtain ⟨U,pad,openU,keep,small,hpad,thick,prices⟩ := exists_material_anchor_jet_buffer op sample compact contains
    label (L.phase i) row phase geo.components (ell := 1) (Δ := 1) (P₁ := H₂) (R₁ := R₁) zero_lt_one zero_lt_one
    (by simpa only [one_mul,mul_one] using hess) (by simpa only [one_mul,mul_one] using rjet)
  refine ⟨U,pad,openU,keep,small,hpad,thick,?_⟩
  intro o r seen hr body cell ε size e
  let full : ℝ≥0 := R₁+1
  have hrow (y : X) (hy : y ∈ ball o r) : (∑ a : Fin q, ‖iteratedFDeriv ℝ 1 (row a) y‖) ≤ (full:ℝ) := by
    simpa only [full,NNReal.coe_add,NNReal.coe_one,mul_one,div_one] using (prices y (cell hy)).2
  have hmax : 0 < max 1 (R.rightInverse:ℝ) := zero_lt_one.trans_le (le_max_left _ _)
  have he : 0 ≤ ε := mul_nonneg (mul_nonneg (materialKernelDriftFactor_pos j).le (by positivity)) hr.le
  have contract : (R.rightInverse:ℝ)*ε < 1 := by
    have half : max 1 (R.rightInverse:ℝ)*((γ:ℝ)/2) = 1/2 := by
      change max 1 (R.rightInverse:ℝ)*((1/max 1 (R.rightInverse:ℝ))/2) = 1/2
      field_simp [hmax.ne']
    have bound := mul_le_mul (le_max_right 1 (R.rightInverse:ℝ)) size he hmax.le
    linarith only [bound,half]
  obtain ⟨c,domain,_,inc,anchor,grow⟩ := geo.exists_normalized_anchor R.rightInverse o seen r hr (cell.trans small) full hrow
    (by simpa only [full,NNReal.coe_add,NNReal.coe_one] using contract) e
  refine ⟨c,domain,inc,?_⟩
  intro P ξ₀ e₀ nominal
  have chart : ball o r ⊆ c.domain := by rw [domain]
  let «D» := P.cell label O
  have paid := materialKernelChart_minor «D» j β u γ Qbar o r ε ((H₂:ℝ)+1) Δ w he size
    (by positivity) hd (Real.rpow_pos_of_pos L.positive _) chart (fun _ ↦ anchor)
    (fun y hy ↦ by
      have hg := grow y hy
      change ‖physicalMaterialShapeRow j L.slope map frame strength y -
        physicalMaterialShapeRow j L.slope map frame strength o‖ ≤ materialKernelDriftFactor j * ((R₁:ℝ) + 1) * r
      simpa only [full, NNReal.coe_add, NNReal.coe_one] using hg) fast mass
    (fun l hl ↦ (phase l hl).mono (cell.trans small))
    (fun y hy l hl ↦ by
      change ‖iteratedFDeriv ℝ 2 (L.phase i l) y‖ ≤ (H₂:ℝ) + 1
      simpa only [mul_one, div_one] using (prices y (cell hy)).1 l hl)
    ξ₀ e₀ nominal.1 nominal.2.1 nominal.2.2
  exact P.measured_atGridMask oGrid mesh index β u R' N label Z contains (contains.trans sample) op
    (body.trans chart) hd h₁ phase first fast high geo
    (fun y hy ↦ paid.2 y (body hy)) (fun y hy ↦ paid.1 y (body hy))

end Output
end CriticalEmbedding.Convergence
end
