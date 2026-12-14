import CriticalEmbedding.Feedback.HistoryObserverRow
import CriticalEmbedding.Feedback.HistoryObserverJets
import CriticalEmbedding.Feedback.HistoryOwnerTransition
import CriticalEmbedding.Feedback.HistoryRowGrades
import CriticalEmbedding.Feedback.HistoryDividedFamily

/-! # Actual owner data give the measured grid geometry

The map comes from the correction grade and the normal rows and frame
from their own purchased grade. Both tables are restricted to J.
The open domain, the inverse, the observer frame and every component
are built at this same site using a single set of transition constants.
-/

noncomputable section
open Set Function Metric Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Convergence.Smoothing Installation Endpoint CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Feedback.PhysicalBand
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

private abbrev gridFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)
private abbrev gridFormSemi (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)
attribute [local instance 2400] gridFormNorm gridFormSemi
private abbrev gridFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)
attribute [local instance 2400] gridFormSpace

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype L] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_grid_row (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (atlas : BufferedScalarAtlas L n M) (window : L → Set M)
    (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (atlas.chart i).source)
    (J : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ P : ℝ, 0 ≤ P ∧
    ∀ site : MixedPhysicalSite (ℕ⊕ℕ) L n M, site.atlas = atlas → site.window = window →
    ∀ (o i : L) {k order Q : ℕ}, J ≤ order → J ≤ Q →
    ∀ (N₀ : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (metric : S ≃L[ℝ] StrongDual ℝ S), N₀.stress = tensor →
    ∀ (room Z : Set X) (t row inverse : ℝ),
      PurchasedNormalRowBounds N₀ metric order room t row inverse →
    let ob := site.chart o
    let own := site.chart i
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let G := site.G ∘ (ob.symm : X → M)
    let frame := N₀.frame ∘ back
    let idn := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let cost := fun j => ∑ l : Fin k, materialTensorPullbackPrice j A*(‖physicalNormalColumnRead tensor l‖*row)
    Z ⊆ site.obs o → room ⊆ N₀.domain → MapsTo back Z room →
    (∀ z ∈ Z, ob.symm z ∈ site.window i) →
    ∀ (v : Pos) (ell Δ α value : ℝ),
      (v:ℝ) ≤ 1 → (v:ℝ) ≤ 2*t → 0 ≤ ell → ell ≤ v → ell/(v:ℝ) ≤ Δ → 0 < α →
      (∀ z ∈ Z, ∀ w : X, α^2*‖w‖^2 ≤ ‖fderiv ℝ G z w‖^2) →
      (∀ j ≤ Q, ∀ z ∈ Z, ell^j*‖iteratedFDeriv ℝ (j+1) G z‖ ≤ value) →
      ∃ O : Set X, IsOpen O ∧ Z ⊆ O ∧ O ⊆ ob.target ∧
      (∀ z ∈ O, physicalMaterialShapeRow tensor site.slope G frame idn z =
        (N₀.row (back z)).comp (historyStress tensor (fderiv ℝ back z))) ∧
      (∀ z ∈ Z, (∑ l : Fin k, ‖iteratedFDeriv ℝ 1
        (normalizedNormalShapeRow site.slope G (physicalShapeColumns frame idn l)) z‖) ≤ cost 1) ∧
      PhysicalSourceRowGeometry tensor site.slope G frame idn O Z ell Δ J
        (α^2) value (cost J) (1+P*inverse) (((J.factorial:ℝ)*A^J)*2) 1 := by
  obtain ⟨A,one,atlasPrice⟩ := history_owner_transition atlas window closed inside J
  obtain ⟨P,nn,read⟩ := history_observer_row (M:=M) tensor A
  refine ⟨A,one,P,nn,?_⟩
  intro site same aligned o i k order Q hj hq N₀ metric nt room Z t row inverse price ob own back
    G frame idn cost seen domain reaches visits v ell Δ α value short fits ep narrow gain pos gram jets
  let N := historyDividedChart (site:=site) (i:=i) N₀
  have smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : Y => (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul _).contMDiff.comp site.smooth
  have hob := nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hown := nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  let V := ob.target ∩ ob.symm ⁻¹' own.source
  have op : IsOpen V := ob.isOpen_inter_preimage_symm own.open_source
  have transition : ContDiffOn ℝ ∞ back V := maximalTransition_contDiffOn hown hob
  let U := V ∩ back ⁻¹' N.domain
  have opened : IsOpen U := transition.continuousOn.isOpen_inter_preimage op N.openDomain
  have sub : Z ⊆ U := fun z hz =>
    ⟨⟨nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ (seen hz),
      site.inside i (visits z hz)⟩,domain (reaches hz)⟩
  have smoothG : ContDiffOn ℝ ∞ G U :=
    ((smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hob)).contDiffOn).mono
      (fun _ hz => hz.1.1)
  obtain ⟨O,free,body,within,imm⟩ := history_observer_immersion G opened sub smoothG pos gram
  have overlap : O ⊆ V := within.trans inter_subset_left
  have maps : MapsTo back O N.domain := fun _ hz => (within hz).2
  have image : back '' Z ⊆ room := by rintro _ ⟨z,hz,rfl⟩; exact reaches hz
  have atPoint (z) (hz : z ∈ O) := read site.G smooth ob own hob hown site.slope N nt z
    (overlap hz).1 (overlap hz).2 (maps hz)
  have coords (z) (hz : z ∈ Z) := atlasPrice site same aligned o i z (seen hz) (visits z hz)
  obtain ⟨lowRows,rows,frames,right⟩ := history_row_grades price v fits hj image
  have low := history_observer_columns site.G smooth ob own hob hown site.slope N O Z free body overlap
    ⟨1,one_pos⟩ le_rfl 1 A row one maps lowRows
    (fun z hz j jp maxJ => (coords z hz).1 j jp (maxJ.trans (le_max_left _ _)))
  have high := history_observer_columns site.G smooth ob own hob hown site.slope N O Z free body overlap
    v short J A row one maps rows
    (fun z hz j jp maxJ => (coords z hz).1 j jp (maxJ.trans (le_max_right _ _)))
  have pose := history_observer_frame N back free body (transition.mono overlap) maps v short J A one frames
    (fun z hz j jp maxJ => (coords z hz).1 j jp (by omega))
  let column := fun l : Fin k => normalizedNormalShapeRow site.slope G (physicalShapeColumns frame idn l)
  have components (l : Fin k) : ContDiffOn ℝ ∞ (column l) O := (high l).1
  refine ⟨O,free,body,overlap.trans inter_subset_left,fun z hz => (atPoint z hz).1,?_,{
    smooth := smoothG.mono within
    immersion := imm
    gram := gram
    position := fun j jh => jets j (jh.trans hq)
    rowSmooth := physicalMaterialShapeRow_smooth tensor site.slope G frame idn components
    onto := fun z hz => (atPoint z hz).2.2.1
    reading := fun z hz => physicalMaterialShapeRow_read tensor site.slope G frame idn
      ((smoothG.mono within).contDiffAt (free.mem_nhds hz))
    normal := fun z hz a => (atPoint z hz).2.1 a
    components := components
    rows := ?_
    frameSmooth := pose.1
    strengthSmooth := contDiffOn_const
    inverse := ?_
    frameJets := ?_ }⟩
  · intro z hz
    apply Finset.sum_le_sum
    intro l _
    have bound := (low l).2.2 1 le_rfl z hz
    rw [show N.stress = tensor from nt] at bound
    simp only [one_pow,one_mul] at bound
    exact bound
  · intro j jp jh z hz
    have ratio := div_nonneg ep v.property.le
    have paid : (ell/(v:ℝ))^j ≤ Δ :=
      (pow_le_pow_of_le_one ratio ((div_le_one v.property).mpr narrow) jp).trans
        (by simpa only [pow_one] using gain)
    have factor : ell^j = (ell/(v:ℝ))^j*(v:ℝ)^j :=
      by rw [←mul_pow,div_mul_cancel₀ _ v.property.ne']
    change (∑ l : Fin k, ell^j*‖iteratedFDeriv ℝ j (column l) z‖) ≤ cost J*Δ
    simp only [cost,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    rw [factor,mul_assoc,mul_comm _ Δ]
    apply mul_le_mul paid _ (mul_nonneg (pow_nonneg v.property.le _) (norm_nonneg _)) (ratio.trans gain)
    have bound := (high l).2.2 j jh z hz
    rw [show N.stress = tensor from nt] at bound
    exact bound
  · intro z hz
    have paid := right _ ⟨z,hz,rfl⟩
    exact (atPoint z (body hz)).2.2.2 inverse _ paid.1 paid.2 (coords z hz).2
  · intro j jh z hz
    refine ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ep narrow j) (norm_nonneg _)).trans
      (pose.2.2 j jh z hz),?_⟩
    by_cases zero : j = 0
    · subst j
      rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.norm_id_le
    · rw [iteratedFDeriv_const_of_ne zero,Pi.zero_apply,norm_zero,mul_zero]
      exact zero_le_one

#print axioms history_grid_row

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
