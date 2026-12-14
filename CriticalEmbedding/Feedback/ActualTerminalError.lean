import CriticalEmbedding.Feedback.ActualTerminalStrain

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport
open Installation Correction.Phase1 Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open Correction.IntegerCarriers GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ContDiff Topology BigOperators TensorProduct
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Pos" => {t : ℝ // 0 < t}

private theorem terminal_chart_smooth {O : Set X} (err : X → ChartForm X)
    (slots : ∀ u v : X, ContDiffOn ℝ ∞ (fun z => err z u v) O) : ContDiffOn ℝ ∞ err O := by
  let b := nativeSlotBasis n
  let read : ChartForm X →ₗ[ℝ] (Fin n × Fin n → ℝ) :=
    { toFun := fun t i => t (b i.1) (b i.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have injective : Injective read := by
    intro F G equal
    have lines (i : Fin n) : F (b i) = G (b i) := by
      have h : (F (b i)).toLinearMap = (G (b i)).toLinearMap :=
        b.ext (fun j => congrFun equal (i,j))
      exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v
    have h : F.toLinearMap = G.toLinearMap := b.ext lines
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v
  have coords : ContDiffOn ℝ ∞ (read ∘ err) O :=
    contDiffOn_pi.mpr (fun i => slots (b i.1) (b i.2))
  apply (read.leftInverse.toContinuousLinearMap.contDiff.comp_contDiffOn coords).congr
  intro z _
  exact (LinearMap.leftInverse_apply_of_inj (f:=read)
    (LinearMap.ker_eq_bot.mpr injective) (err z)).symm

private theorem terminal_chart_jet {J : ℕ} {width : Pos} {O : Set X} (op : IsOpen O)
    (err : X → ChartForm X) {total : ℝ} (nn : 0 ≤ total)
    (slots : ∀ u v : X, ForcingJet J width O O (fun z => err z u v) (total*‖u‖*‖v‖)) :
    ForcingJet J width O O err total := by
  have smooth : ContDiffOn ℝ ∞ err O :=
    terminal_chart_smooth err (fun u v => (slots u v).smooth)
  refine ⟨smooth,smooth.of_le (by simp),nn,?_⟩
  intro k hk z hz
  have atPoint : ContDiffAt ℝ k err z := (smooth.contDiffAt (op.mem_nhds hz)).of_le (by simp)
  exact weighted_bilinear_jet_norm_le atPoint width.property nn
    (fun u v => (slots u v).budget.2.2 k hk z hz)

private theorem terminal_product_norm (j : S ≃ₗ[ℝ] SymmetricSquare X) (u v : X) :
    ‖j.symm (symmetricSquareProduct X u v)‖ ≤ ‖normalMeanStressReader j‖*‖u‖*‖v‖ := by
  let t := j.symm (symmetricSquareProduct X u v)
  let R := normalMeanStressReader j
  obtain ⟨f,hf,eval⟩ := exists_dual_vector'' ℝ t
  have value : R f u v = ‖t‖ := eval
  calc
    ‖t‖ = ‖R f u v‖ := by rw [value,norm_norm]
    _ ≤ ‖R‖*‖u‖*‖v‖ := (R f).le_of_opNorm₂_le_of_le (R.unit_le_opNorm f hf) le_rfl le_rfl

/-- The reader and the real projection are fixed before selecting a
slot, a path or a terminal source. -/
def registeredTerminalReaderPrice (j : S ≃ₗ[ℝ] SymmetricSquare X) (price : ℝ) : ℝ :=
  ‖Complex.reCLM‖*price*‖normalMeanStressReader j‖

theorem registered_terminal_reader_nonneg (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {price : ℝ} (pn : 0 ≤ price) : 0 ≤ registeredTerminalReaderPrice j price :=
  mul_nonneg (mul_nonneg (norm_nonneg _) pn) (norm_nonneg _)

/-- Read the real strain of the actual first field minus the oscillating
folded row. The same chart tensor supplies the lower-order component
estimates for the packet and the full operator jet for pullback. -/
theorem registered_terminal_real_strain
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (e : OpenPartialHomeomorph M X)
    (σ : ℝ) (F U V : M → Y) {O : Set X} (op : IsOpen O)
    (rows : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)) (phase : X → ℂ)
    {J : ℕ} (d : Pos) {price E : ℝ} (pn : 0 ≤ price) (en : 0 ≤ E) :
    let width : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
    let ur := linearStrain (I:=IM) σ F U
    let vr := linearStrain (I:=IM) σ F V
    let total := registeredTerminalReaderPrice j price * E
    (∀ u v : X,
      let s := j.symm (symmetricSquareProduct X u v)
      ForcingJet J width O O (fun z =>
        (quarticPacketComponent e u v ur z : ℂ) + Complex.I*(quarticPacketComponent e u v vr z : ℂ)
          - phase z*((rows.1 z s : ℂ)+Complex.I*(rows.2 z s : ℂ))) (price*E*‖s‖)) →
    0 ≤ total ∧ ∃ err : X → ChartForm X,
      ContDiffOn ℝ ∞ err O ∧
      (∀ z ∈ O, ∀ u v : X, quarticPacketComponent e u v ur z -
        (phase z * integerReturnPrincipal j rows u v z).re = err z u v) ∧
      (∀ k ≤ J, ∀ u v : X, ForcingJet k width O O (fun z => err z u v) (total*‖u‖*‖v‖)) ∧
      ForcingJet J width O O err total := by
  intro width ur vr total receipt
  let forcing := fun z => Complex.ofRealCLM.comp (rows.1 z) +
    Complex.I • (Complex.ofRealCLM.comp (rows.2 z))
  let err := fun z => chartTensorField e ur z -
    normalMeanStressReader j (Complex.reCLM.comp (phase z • forcing z))
  have read (z u v : X) :
      quarticPacketComponent e u v ur z - (phase z * integerReturnPrincipal j rows u v z).re =
        err z u v := by rfl
  have nn : 0 ≤ total := mul_nonneg (registered_terminal_reader_nonneg j pn) en
  have slots (u v : X) : ForcingJet J width O O (fun z => err z u v) (total*‖u‖*‖v‖) := by
    let s := j.symm (symmetricSquareProduct X u v)
    have le : ‖Complex.reCLM‖*(price*E*‖s‖) ≤ total*‖u‖*‖v‖ := by
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (terminal_product_norm j u v) (mul_nonneg pn en)) (norm_nonneg Complex.reCLM)).trans_eq
      unfold total registeredTerminalReaderPrice
      ring
    have realPart := ForcingJet.linear op Subset.rfl Complex.reCLM (receipt u v)
    refine ForcingJet.congr op Subset.rfl (realPart.increase le) ?_
    intro z _
    change err z u v = ((quarticPacketComponent e u v ur z : ℂ) +
      Complex.I*(quarticPacketComponent e u v vr z : ℂ) -
        phase z * integerReturnPrincipal j rows u v z).re
    rw [← read]
    simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]
  have full := terminal_chart_jet op err nn slots
  refine ⟨nn,err,full.smooth,fun z _ => read z,?_,full⟩
  intro k hk u v
  have jet := slots u v
  exact ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
    fun q hq z hz => jet.budget.2.2 q (hq.trans hk) z hz⟩

#print axioms registeredTerminalReaderPrice
#print axioms registered_terminal_reader_nonneg
#print axioms registered_terminal_real_strain

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
