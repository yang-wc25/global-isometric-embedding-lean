import CriticalEmbedding.Convergence.PhysicalTerminalSourceBuffers

/-!
# One comparison tolerance for all terminal orders

The first-order material column bound and the model conorm determine a
single tolerance for the divided motion. The coefficient for each jet
order is chosen separately after this tolerance. A determinant buffer
around the compact forcing support is selected only after the observed
samples and their actual comparison have been fixed.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Convergence
open Installation Installation.PolarGap Correction.Phase1 Correction.IntegerCarriers NewBatch09
open CriticalEmbedding.Phase1 Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n q : ℕ}
local notation "Model" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Q" => CriticalEmbedding.E q
local notation "Form" => Model →L[ℝ] Model →L[ℝ] ℝ
set_option backward.isDefEq.respectTransparency false
private abbrev measuredRowsMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev measuredRowsMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev measuredRowsMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)
private abbrev measuredRowsMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
attribute [local instance 2300] measuredRowsMapNorm measuredRowsMapSeminorm measuredRowsMapSpace measuredRowsMapOpNorm
@[reducible] private local instance measuredRowsDualNorm : NormedAddCommGroup (Model →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance measuredRowsDualSpace : NormedSpace ℝ (Model →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance measuredRowsFormNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance measuredRowsFormSpace : NormedSpace ℝ Form := inferInstance
@[reducible] private local instance measuredRowsSynthNorm : NormedAddCommGroup (Q →L[ℝ] Form) := ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance measuredRowsSynthSpace : NormedSpace ℝ (Q →L[ℝ] Form) := inferInstance

open Installation.FirstJetClass Installation.NativeAccelerationJets

/-- The frame and its held strength are smooth on the working domain.
Only sampled points enter the price of their first columns or the
conorm of their original synthesis map. -/
structure MeasuredFrameSamples (μ : ℝ) (f : Model → Y) (frame : Model → Q →L[ℝ] Y)
    (strength : Model → Q →L[ℝ] Q) (O Z : Set Model) (R α : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ frame O
  held : ContDiffOn ℝ ∞ strength O
  normal : ∀ x ∈ O, ∀ v, frame x v ∈ firstJetNormal (fderiv ℝ f x)
  first : ∀ i, ∀ x ∈ Z, ‖physicalShapeColumns frame strength i x‖ ≤ R ∧
    ‖fderiv ℝ (physicalShapeColumns frame strength i) x‖ ≤ R
  floor : ∀ x ∈ Z, ∀ v : Q, α*‖v‖ ≤ ‖normalRowSynthesis μ f
    (physicalShapeColumns frame strength) x v‖

/-- The finite prices charge only the derivatives of the old frame, its
strength, columns and rows. Both Hessians are supplied by the measured
execution itself. -/
def MeasuredFrameJets (b μ : ℝ) (f : Model → Y) (frame : Model → Q →L[ℝ] Y)
    (strength : Model → Q →L[ℝ] Q) (Z : Set Model) (N : ℕ) (F₀ E₀ V Rold : ℝ) : Prop :=
  (∀ k ≤ N, ∀ x ∈ Z, b^(k-1)*‖iteratedFDeriv ℝ k frame x‖ ≤ F₀ ∧
    b^(k-1)*‖iteratedFDeriv ℝ k strength x‖ ≤ E₀) ∧
  ∀ i k, k ≤ N → ∀ x ∈ Z, b^(k-1)*‖iteratedFDeriv ℝ k
    (physicalShapeColumns frame strength i) x‖ ≤ V ∧
    b^(k-1)*‖iteratedFDeriv ℝ k (normalizedNormalShapeRow μ f
      (physicalShapeColumns frame strength i)) x‖ ≤ Rold

/-- The tolerance is independent of the moment order, the derivative
order, and all prices for higher derivatives. The returned row conorm
is for the actual transported frame at each original sample. -/
theorem exists_measured_terminal_transport (B a R α : ℝ) (ha : 0 < a) (hα : 0 < α) :
    ∃ low : ℝ, 0 < low ∧
    ∀ (N : ℕ) (Hu F₀ E₀ V Rold : ℝ), 0 ≤ F₀ → 0 ≤ E₀ →
    ∃ R₀ Fnew : ℝ, 0 ≤ R₀ ∧ 0 ≤ Fnew ∧
    ∀ (b μ Δ : ℝ) (ell : {r : ℝ // 0 < r}), (ell : ℝ) ≤ b → b ≤ 1 →
      (ell : ℝ) ≤ Δ → 0 < μ → μ ≤ 1 →
    ∀ (O Z : Set Model), IsOpen O → Z ⊆ O → ∀ f fbar : Model → Y,
    let u := μ⁻¹ • (fbar-f)
    ContDiffOn ℝ ∞ f O → ContDiffOn ℝ ∞ fbar O →
    (∀ x ∈ Z, fderiv ℝ f x ∈ firstJets B a ∧ ‖ShapeResponse.rawHessian f x‖ ≤ R ∧
      ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖ ≤ R) →
    (∀ x ∈ Z, ‖fderiv ℝ u x‖ ≤ low ∧ ‖ShapeResponse.rawHessian u x‖ ≤ low ∧
      ‖fderiv ℝ (ShapeResponse.rawHessian u) x‖ ≤ low) →
    (∀ k ≤ N, ∀ x ∈ Z, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian f) x‖ ≤ 1 ∧
      b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖ ≤ Hu) →
    ∀ (frame : Model → Q →L[ℝ] Y) (strength : Model → Q →L[ℝ] Q),
    MeasuredFrameSamples μ f frame strength O Z R α →
    MeasuredFrameJets b μ f frame strength Z N F₀ E₀ V Rold →
    let moved := carrierTransportedFrame f fbar frame
    (∀ x ∈ Z, ∀ v : Q, (α/2)*‖v‖ ≤ ‖normalRowSynthesis μ fbar
      (physicalShapeColumns moved strength) x v‖) ∧
    ∀ (cG G₀ : ℝ), 0 < cG → (∀ x ∈ Z, ∀ v : Model, cG*‖v‖^2 ≤ ‖fderiv ℝ fbar x v‖^2) →
    (∀ k ≤ N, ∀ x ∈ Z, (ell : ℝ)^k*‖iteratedFDeriv ℝ (k+1) fbar x‖ ≤ G₀) →
    ∀ (K : Set Model), IsCompact K → K ⊆ Z →
    ∀ det : Model → ℝ, ContinuousOn det O → (∀ y ∈ Z, Δ ≤ det y) →
    ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
      (j : S ≃ₗ[ℝ] SymmetricSquare Model),
    ∃ (Ω : Set Model) (δ : ℝ), IsOpen Ω ∧ Z ⊆ Ω ∧ Ω ⊆ O ∧ 0 < δ ∧ thickening δ K ⊆ Ω ∧
      (∀ x ∈ Ω, Δ/2 ≤ det x) ∧ PhysicalSourceRowGeometry j μ fbar moved strength
        Ω Z ell (Δ/2) N cG G₀ (2*R₀) (physicalShapeRieszPrice j/(α/2)) Fnew (E₀+1) := by
  obtain ⟨low,hLow,small,compare⟩ :=
    exists_terminal_sampled_comparison_floor (n:=n) (q:=q) B a R α ha hα
  refine ⟨low,hLow,?_⟩
  intro N Hu F₀ E₀ V Rold hF hE
  obtain ⟨R₀,Fnew,hR,hFnew,transport⟩ :=
    exists_terminal_sampled_transport_prices (n:=n) (q:=q) N B a 1 Hu F₀ E₀ V Rold ha hF hE
  refine ⟨R₀,Fnew,hR,hFnew,?_⟩
  intro b μ Δ ell eb hb ed hμ hμ₁ O Z openO sample f fbar u smooth current first motion
    hess frame strength base jets moved
  have regular : ContDiffOn ℝ ∞ u O := (current.sub smooth).const_smul μ⁻¹
  have columns (i : Fin q) : ContDiffOn ℝ ∞ (physicalShapeColumns frame strength i) O :=
    base.smooth.clm_apply (base.held.clm_apply contDiffOn_const)
  have movedFloor := compare f fbar μ hμ hμ₁ O Z openO sample smooth regular first motion
    frame strength columns (fun _ x hx ↦ base.normal x hx _) base.first base.floor
  refine ⟨movedFloor,?_⟩
  intro cG G₀ positive gram pos K compact body det dc minor S _ _ _ j
  obtain ⟨U,opened,keep,inside,sm,normals,rows,ops⟩ :=
    transport b μ Δ ell eb hb ed hμ hμ₁ O Z openO sample f fbar smooth regular
      (fun x hx ↦ (first x hx).1) (fun x hx ↦ (motion x hx).1.trans small)
      frame strength base.smooth base.held base.normal
      (fun k hk x hx ↦ ⟨(hess k hk x hx).1,(hess k hk x hx).2,jets.1 k hk x hx⟩) jets.2
  obtain ⟨Ω,δ,op,stay,sub,hd,pad,margin,geometry⟩ :=
    exists_buffered_physicalSourceRowGeometry j μ fbar moved strength opened keep compact body
      (current.mono inside) sm (base.held.mono inside) normals det (dc.mono inside)
      positive (half_pos hα) (ell.property.trans_le ed) N gram movedFloor minor pos rows ops
  exact ⟨Ω,δ,op,stay,sub.trans inside,hd,pad,margin,geometry⟩

#print axioms exists_measured_terminal_transport
end CriticalEmbedding.Convergence
end
