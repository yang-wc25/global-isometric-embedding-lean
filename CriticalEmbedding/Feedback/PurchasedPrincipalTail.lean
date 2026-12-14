import CriticalEmbedding.Feedback.PurchasedGramClocks
import CriticalEmbedding.Feedback.ActualPrincipalRemainder
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets

/-!
# The measured difference of the two actual integer principals

Folding keeps the original negative sine row. The same stress reader
evaluates each row on both tangent arguments before multiplication by
the material carrier. An affine model only needs to agree on the live
cutoff, since both ordered remainder terms vanish elsewhere.
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Smoothing Endpoint Installation Installation.FirstJetClass Installation.PolarGap Correction.Phase1
open Installation.NativeAccelerationJets CriticalEmbedding.Phase1 Correction.IntegerCarriers

variable {n : ℕ} {M κ : Type*} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Form" => ChartForm X
local notation "Rows" => (X → StrongDual ℝ S) × (X → StrongDual ℝ S)
local notation "Label" => κ →₀ ℤ
local notation "Pos" => {t : ℝ // 0 < t}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

private abbrev purchasedTailSemi (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ) (E:=V) (F:=StrongDual ℝ V)

private abbrev purchasedTailSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂:=RingHom.id ℝ) (𝕜':=ℝ) (E:=V) (F:=StrongDual ℝ V)

private abbrev purchasedTailNorm (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    Norm (StrongDual ℝ W →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂:=RingHom.id ℝ) (E:=StrongDual ℝ W) (F:=V →L[ℝ] V →L[ℝ] ℝ)

attribute [local instance 2400] purchasedTailSemi purchasedTailSpace
attribute [local instance 2500] purchasedTailNorm

def purchasedTailPrice (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (osc fee : ℝ) : ℝ :=
  let row := ‖normalMeanStressReader j‖*fee
  (2:ℝ)^N*(‖Complex.reCLM‖*osc)*row + (2:ℝ)^N*(‖Complex.imCLM‖*osc)*row

def purchasedTailTensor (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (model : X → ℂ) (tail : Rows) (y : X) : Form :=
  (model y).re • normalMeanStressReader j (tail.1 y) -
    (model y).im • normalMeanStressReader j (tail.2 y)

theorem purchased_tail_tensor_jet (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω) {N : ℕ} {d : Pos} {osc fee : ℝ}
    {model : X → ℂ} {tail : Rows}
    (phase : ForcingJet N d Ω Z model osc)
    (rows : ForcingJet N d Ω Z tail.1 fee ∧ ForcingJet N d Ω Z tail.2 fee) :
    ForcingJet N d Ω Z (purchasedTailTensor j model tail) (purchasedTailPrice j N osc fee) := by
  let read := normalMeanStressReader j
  have re := ForcingJet.product op inside (ForcingJet.linear op inside Complex.reCLM phase)
    (ForcingJet.linear op inside read rows.1)
  have im := ForcingJet.product op inside (ForcingJet.linear op inside Complex.imCLM phase)
    (ForcingJet.linear op inside read rows.2)
  exact ForcingJet.sub op inside re im

theorem purchased_tail_tensor_exact (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {Ω : Set X} {carrier model : X → ℂ} {raw early tail : Rows}
    (split : raw = early+tail)
    (realizes : ∀ y ∈ Ω, carrier y = model y ∨ (tail.1 y = 0 ∧ tail.2 y = 0))
    {y : X} (hy : y ∈ Ω) (u v : X) :
    (carrier y * (integerReturnPrincipal j raw u v y -
      integerReturnPrincipal j early u v y)).re = purchasedTailTensor j model tail y u v := by
  have value (w : StrongDual ℝ S) :
      normalMeanStressReader j w u v = w (j.symm (symmetricSquareProduct X u v)) := rfl
  have reduce : integerReturnPrincipal j raw u v y - integerReturnPrincipal j early u v y =
      integerReturnPrincipal j tail u v y := by
    rw [split]
    simp only [integerReturnPrincipal,Prod.fst_add,Prod.snd_add,Pi.add_apply,
      ContinuousLinearMap.add_apply,Complex.ofReal_add]
    ring
  rw [reduce]
  rcases realizes y hy with agree | ⟨gone₁,gone₂⟩
  · rw [agree]
    simp only [integerReturnPrincipal,purchasedTailTensor,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,value,smul_eq_mul,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  · simp [integerReturnPrincipal,purchasedTailTensor,gone₁,gone₂]

/-- On every measured point, charge the difference inside the carrier.
This remains meaningful when the folded pair vanishes or the fee is zero. -/
theorem purchased_principal_difference (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω) {N : ℕ} {d : Pos} {osc fee : ℝ}
    {carrier model : X → ℂ} {raw early tail : Rows}
    (split : raw = early+tail)
    (realizes : ∀ y ∈ Ω, carrier y = model y ∨ (tail.1 y = 0 ∧ tail.2 y = 0))
    (phase : ForcingJet N d Ω Z model osc)
    (rows : ForcingJet N d Ω Z tail.1 fee ∧ ForcingJet N d Ω Z tail.2 fee)
    (u v : X) :
    ForcingJet N d Ω Z (fun y => (carrier y * (integerReturnPrincipal j raw u v y -
      integerReturnPrincipal j early u v y)).re)
      (purchasedTailPrice j N osc fee*(‖u‖*‖v‖)) := by
  have jet := purchased_tail_tensor_jet j op inside phase rows
  exact ForcingJet.congr op inside (ForcingJet.bilinear_component op inside jet u v)
    (fun _ hy => purchased_tail_tensor_exact j split realizes hy u v)

private def purchased_component_window {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω)
    {N k : ℕ} {d : Pos} {fee : ℝ} {f : X → ℝ}
    (jet : ForcingJet N d Ω Z f fee) {z : X} (hz : z ∈ Z) (hk : k ≤ N) :
    QuarticComponentJet f z k d fee := by
  refine ⟨Ω,op,inside hz,(jet.smooth z (inside hz)).of_le (by simp),?_⟩
  rw [iteratedFDerivWithin_of_isOpen k op (inside hz)]
  exact jet.budget.2.2 k hk z hz

/-- Restore the actual source in both local consumers. The already
chosen fields, chart, wavelength and source orientation are unchanged. -/
theorem purchased_principal_restore (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω) {N : ℕ} {d : Pos} {osc fee : ℝ}
    {carrier model : X → ℂ} {raw early tail : Rows}
    (split : raw = early+tail)
    (realizes : ∀ y ∈ Ω, carrier y = model y ∨ (tail.1 y = 0 ∧ tail.2 y = 0))
    (phase : ForcingJet N d Ω Z model osc)
    (rows : ForcingJet N d Ω Z tail.1 fee ∧ ForcingJet N d Ω Z tail.2 fee)
    (u v : X) {z : X} (hz : z ∈ Z) {k : ℕ} (hk : k ≤ N) :
    let cost := purchasedTailPrice j N osc fee*(‖u‖*‖v‖)
    let P := integerReturnPrincipal j early u v
    let Q := integerReturnPrincipal j raw u v
    (∀ (strain : X → ℝ) (c : ℝ),
      QuarticComponentJet (fun y => strain y-(carrier y*P y).re) z k d c →
      Nonempty (QuarticComponentJet (fun y => strain y-(carrier y*Q y).re) z k d (c+cost))) ∧
    (∀ (V : QuarticModeField n M) (F : M → Y) (e : OpenPartialHomeomorph M X)
      (σ w c : ℝ), w ≠ 0 → QuarticModeGerm V F e u v z k σ d w c carrier P →
      Nonempty (QuarticModeGerm V F e u v z k σ d w (c+cost) carrier Q)) := by
  intro cost P Q
  let jet := purchased_component_window op inside
    (purchased_principal_difference j op inside split realizes phase rows u v) hz hk
  refine ⟨?_,?_⟩
  · intro strain c solved
    exact ⟨QuarticComponentJet.complete_principal (strain:=strain) (carrier:=carrier)
      (early:=P) (full:=Q) solved jet d.property.le⟩
  intro V F e σ w c hw old
  exact ⟨QuarticModeGerm.complete_principal (full:=Q) old jet d.property.le hw⟩

/-- Complete the local cost required by the signed harmonic slots.
The tensor on the entire window changes by subtraction of the measured
omitted contribution, with the sum of the two component budgets. -/
theorem purchased_full_strain_tensor (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω) {N : ℕ} {d : Pos} {osc fee : ℝ}
    {carrier model : X → ℂ} {raw early tail : Rows}
    (split : raw = early+tail)
    (realizes : ∀ y ∈ Ω, carrier y = model y ∨ (tail.1 y = 0 ∧ tail.2 y = 0))
    (phase : ForcingJet N d Ω Z model osc)
    (rows : ForcingJet N d Ω Z tail.1 fee ∧ ForcingJet N d Ω Z tail.2 fee)
    {e : OpenPartialHomeomorph M X} {V : QuarticModeField n M} {F : M → Y} {σ c : ℝ}
    {err : X → Form} (cn : 0 ≤ c) (smooth : ContDiffOn ℝ ∞ err Ω)
    (solved : ∀ y ∈ Ω, ∀ u v : X, quarticPacketComponent e u v
      (linearStrain (I:=IM) σ F V.realField) y -
      (carrier y * integerReturnPrincipal j early u v y).re = err y u v)
    (paid : ∀ u v, ForcingJet N d Ω Z (fun y => err y u v) (c*‖u‖*‖v‖)) :
    let total := c + purchasedTailPrice j N osc fee
    let fullErr := err - purchasedTailTensor j model tail
    0 ≤ total ∧ ContDiffOn ℝ ∞ fullErr Ω ∧
    (∀ y ∈ Ω, ∀ u v : X, quarticPacketComponent e u v
      (linearStrain (I:=IM) σ F V.realField) y -
      (carrier y * integerReturnPrincipal j raw u v y).re = fullErr y u v) ∧
    ∀ k ≤ N, ∀ u v : X, ForcingJet k d Ω Z (fun y => fullErr y u v) (total*‖u‖*‖v‖) := by
  intro total fullErr
  have jet := purchased_tail_tensor_jet j op inside phase rows
  refine ⟨add_nonneg cn jet.budget.2.1,smooth.sub jet.smooth,?_,?_⟩
  · intro y hy u v
    change _ = err y u v - purchasedTailTensor j model tail y u v
    rw [← solved y hy u v,← purchased_tail_tensor_exact j split realizes hy u v,
      mul_sub,Complex.sub_re]
    ring
  intro k hk u v
  have rawJet := ForcingJet.sub op inside (paid u v) (ForcingJet.bilinear_component op inside jet u v)
  have price : c*‖u‖*‖v‖ + purchasedTailPrice j N osc fee*(‖u‖*‖v‖) = total*‖u‖*‖v‖ := by
    dsimp only [total]
    ring
  rw [price] at rawJet
  exact ⟨rawJet.smooth,rawJet.smooth.of_le (by simp),rawJet.budget.2.1,
    fun i hi => rawJet.budget.2.2 i (hi.trans hk)⟩

section Ordered
variable {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
  {pc : WeightCarrierTable C}
  (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
  (kc : LiftedWeightCarriers pc (κ →₀ ℤ))

/-- The genuine folded source on the left is fixed by all three
previous weights. Neither a pure word nor a collision is dropped:
the two low-order bills are exactly those of full–tail and tail–early. -/
theorem purchased_ordered_principal (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (e ob : OpenPartialHomeomorph M X) (m : Label) (i : Fin 3) (mask : X → ℝ)
    (E₁ T₁ : PurchasedClocks n A.count) (E₂ T₂ : PurchasedClocks n B.count)
    (E₃ T₃ : PurchasedClocks n C.count)
    {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω) {N : ℕ} {d : Pos} {osc b c : ℝ}
    (φ : κ → X → ℝ) (wave : κ → ℝ) (model : X → ℂ) (phase : ForcingJet N d Ω Z model osc)
    (agree : ∀ y ∈ Ω, mask y ≠ 0 → materialIntegerPhase m φ wave y = model y) :
    let R := (ob : M → X) ∘ (e.symm : X → M)
    let F := fullIntegerVelocityOperators pa ob
    let G := fullIntegerVelocityOperators pb ob
    let H := fullIntegerVelocityOperators pc ob
    let Q := purchasedOrderedRows ka kb kc j e ob m i mask
    let early := Q E₁ E₁ E₂ E₂ E₃ E₃
    let cross := Q F T₁ G T₂ H T₃
    let rest := Q T₁ E₁ T₂ E₂ T₃ E₃
    let raw := quarticFoldedSourceRows j ka kb kc e ob m i mask
    let carrier := materialIntegerPhase m φ wave
    let fee := purchasedTailPrice j N osc (b+c)
    (∀ y, mask y ≠ 0 → ∀ s, F (R y) s = E₁ (R y) s + T₁ (R y) s) →
    (1 ≤ i.val → ∀ y, mask y ≠ 0 → ∀ s, G (R y) s = E₂ (R y) s + T₂ (R y) s) →
    (2 ≤ i.val → ∀ y, mask y ≠ 0 → ∀ s, H (R y) s = E₃ (R y) s + T₃ (R y) s) →
    (ForcingJet N d Ω Z cross.1 b ∧ ForcingJet N d Ω Z cross.2 b) →
    (ForcingJet N d Ω Z rest.1 c ∧ ForcingJet N d Ω Z rest.2 c) →
    (∀ u v, ForcingJet N d Ω Z (fun y => (carrier y*(integerReturnPrincipal j raw u v y -
      integerReturnPrincipal j early u v y)).re) (fee*(‖u‖*‖v‖))) ∧
    (∀ z ∈ Z, ∀ k ≤ N, ∀ u v : X,
      let cost := fee*(‖u‖*‖v‖)
      let P := integerReturnPrincipal j early u v
      let Q₁ := integerReturnPrincipal j raw u v
      (∀ (strain : X → ℝ) (old : ℝ),
        QuarticComponentJet (fun y => strain y-(carrier y*P y).re) z k d old →
        Nonempty (QuarticComponentJet (fun y => strain y-(carrier y*Q₁ y).re) z k d (old+cost))) ∧
      (∀ (V : QuarticModeField n M) (f : M → Y) (σ w old : ℝ), w ≠ 0 →
        QuarticModeGerm V f e u v z k σ d w old carrier P →
        Nonempty (QuarticModeGerm V f e u v z k σ d w (old+cost) carrier Q₁))) ∧
    ∀ (V : QuarticModeField n M) (f : M → Y) (σ old : ℝ) (err : X → Form),
      0 ≤ old → ContDiffOn ℝ ∞ err Ω →
      (∀ y ∈ Ω, ∀ u v : X, quarticPacketComponent e u v
        (linearStrain (I:=IM) σ f V.realField) y -
        (carrier y * integerReturnPrincipal j early u v y).re = err y u v) →
      (∀ u v, ForcingJet N d Ω Z (fun y => err y u v) (old*‖u‖*‖v‖)) →
      let total := old + fee
      let fullErr := err - purchasedTailTensor j model (cross+rest)
      0 ≤ total ∧ ContDiffOn ℝ ∞ fullErr Ω ∧
      (∀ y ∈ Ω, ∀ u v : X, quarticPacketComponent e u v
        (linearStrain (I:=IM) σ f V.realField) y -
        (carrier y * integerReturnPrincipal j raw u v y).re = fullErr y u v) ∧
      ∀ k ≤ N, ∀ u v : X, ForcingJet k d Ω Z (fun y => fullErr y u v) (total*‖u‖*‖v‖) := by
  intro R F G H Q early cross rest raw carrier fee one two three fst snd
  obtain ⟨eq,off⟩ := purchased_ordered_rows_split ka kb kc j e ob m i mask
    E₁ T₁ E₂ T₂ E₃ T₃ one two three
  have split : raw = early + (cross+rest) := eq
  have realizes : ∀ y ∈ Ω, carrier y = model y ∨
      ((cross+rest).1 y = 0 ∧ (cross+rest).2 y = 0) := by
    intro y hy
    by_cases h : mask y = 0
    · exact Or.inr (off y h).2.2
    exact Or.inl (agree y hy h)
  have budget : ForcingJet N d Ω Z (cross+rest).1 (b+c) ∧
      ForcingJet N d Ω Z (cross+rest).2 (b+c) :=
    ⟨ForcingJet.add op inside fst.1 snd.1,ForcingJet.add op inside fst.2 snd.2⟩
  refine ⟨purchased_principal_difference j op inside split realizes phase budget,?_,?_⟩
  · intro z hz k hk u v cost P Q₁
    have trial := purchased_principal_restore (M:=M) j op inside split realizes phase budget u v hz hk
    exact ⟨trial.1,fun V f => trial.2 V f e⟩
  intro V f σ old err nonneg reg solved paid
  exact purchased_full_strain_tensor (e:=e) (V:=V) (F:=f) (σ:=σ) j op inside
    split realizes phase budget nonneg reg solved paid

end Ordered

#print axioms purchased_tail_tensor_jet
#print axioms purchased_tail_tensor_exact
#print axioms purchased_principal_difference
#print axioms purchased_principal_restore
#print axioms purchased_full_strain_tensor
#print axioms purchased_ordered_principal

end CriticalEmbedding.Convergence
end
