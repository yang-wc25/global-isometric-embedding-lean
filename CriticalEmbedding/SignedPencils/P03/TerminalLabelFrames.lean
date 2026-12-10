import CriticalEmbedding.SignedPencils.P03.MeasuredAngularFailureDimension

/-! # The actual terminal span when its rank changes

Choose a basis from the original finite list of terminal covectors at
each material point. Every possible list of labels defines a fixed
smooth operator on the entire mark chart. Countable intersection of the
raw elections allows the appropriate list to be chosen after the mark. -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Filter Topology MeasureTheory GlobalEmbedding.Paper SignedPencilScratch
open scoped ContDiff MeasureTheory

section Labels

variable {I X A : Type*} [Fintype I]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {l : ℕ}

def terminalLabelFrame (labels : Fin l → I) (β : I → X) : RealChartSpace l →L[ℝ] X :=
  (Fintype.linearCombination ℝ (fun i => β (labels i))).toContinuousLinearMap

theorem terminalLabelFrame_smooth (labels : Fin l → I) (β : A → I → X)
    (O : Set A) (hβ : ∀ i, ContDiffOn ℝ ∞ (fun a => β a i) O) :
    ContDiffOn ℝ ∞ (fun a => terminalLabelFrame labels (β a)) O := by
  let e := (LinearMap.toContinuousLinearMap : (RealChartSpace l →ₗ[ℝ] X) ≃ₗ[ℝ] (RealChartSpace l →L[ℝ] X))
  let L := (e.toLinearMap.comp (Fintype.bilinearCombination ℝ ℝ :
    (Fin l → X) →ₗ[ℝ] (Fin l → ℝ) →ₗ[ℝ] X)).toContinuousLinearMap
  exact L.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => hβ (labels i))

theorem terminalLabelFrame_range (labels : Fin l → I) (β : I → X) :
    (terminalLabelFrame labels β).range=span ℝ (range fun i => β (labels i)) :=
  Fintype.range_linearCombination ℝ _

theorem exists_terminalLabelFrame (β : I → X) :
    ∃ labels : Fin (finrank ℝ (span ℝ (range β))) → I,
      Function.Injective (terminalLabelFrame labels β) ∧ (terminalLabelFrame labels β).range=span ℝ (range β) := by
  classical
  obtain ⟨g,hg,hs,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range β)
  choose labels he using hg
  have h : (fun i => β (labels i))=g := funext he
  refine ⟨labels,?_,?_⟩
  · change Function.Injective (Fintype.linearCombination ℝ (fun i => β (labels i)))
    rw [h]
    exact hi.fintypeLinearCombination_injective
  · rw [terminalLabelFrame_range,h,hs]

end Labels

section Raw

variable {I Z N V S X : Type*} [Fintype I]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {n p J cut : ℕ} (B : Z →L[ℝ] N) (hB : Function.Surjective B)
  (M : S × V → MaterialCubicOperator Z X) (β : S × V → I → X)
  (O : Set (S × V)) (hO : IsOpen O) (hM : ContDiffOn ℝ ∞ M O)
  (hβ : ∀ i, ContDiffOn ℝ ∞ (fun s => β s i) O)
  (D : Set (RealChartSpace p × S)) (hD : IsOpen D)
  (C : RealChartSpace p × S → Z →L[ℝ] N) (sec : RealChartSpace p × S → V)
  (hpiv : ∀ z ∈ D, (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C z))).IsInvertible)
  (hF : ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph B hB (C z),sec z)) D)
  (hr : ∀ z ∈ D, Function.Surjective (fderiv ℝ (fun q => (supportedRankKernelGraph B hB (C (q,z.2)),sec (q,z.2))) z.1))

private local instance tlfSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

include hO hM hβ hD hpiv hF hr in
/-- Pointwise label spans of different dimensions share the same original
raw election. Only their actual dimension at a qualifying mark is used;
the spanning subset is chosen inside the proof at that very mark. -/
theorem ae_supported_label_span_angular_bounds
    (hX : finrank ℝ X=n) (hZ : finrank ℝ Z=n+(n-1)) (hN : finrank ℝ N=n-1)
    (hn : 1≤n) (hmarks : finrank ℝ S≤n+1+n/20) (hbudget : ∀ r<cut, SchurMarkedDimension n r (J+1)) :
    ∀ᵐ q : RealChartSpace p, ∀ a, (q,a) ∈ D →
      let s := (a,sec (q,a))
      s ∈ O → ∀ hi : Function.Injective (materialCubicForm (M s)),
      let W := materialCubicHeld (M s)
      let D₀ := supportedMaterialResidual (M s) hi (C (q,a))
      let P := span ℝ (range (β s))
      n/20-1≤finrank ℝ P →
      (∀ v : W, ∀ x y : X, (v : LinearMap.BilinForm ℝ X) x y=(v : LinearMap.BilinForm ℝ X) y x) →
      (∀ x : X, x ≠ 0 → finrank ℝ (W.subtype.flip x).ker ≤ finrank ℝ X-1+J) →
      (∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y) ≤ J) →
      (∀ v : D₀.ker, v ≠ 0 → 97*n/100 ≤ finrank ℝ (kernelForm W D₀ v).range) →
      (∀ r<cut, AngularFailureBranchBound W D₀ ⊤ r (n-1-pencilTestDim 96 n)) ∧
      (∀ r<cut, AngularFailureBranchBound W D₀ P r (n-1-pencilTestDim 96 n)) := by
  classical
  let Pat := (l : {m : ℕ // n/20-1≤m}) × (Fin l.val → I)
  have heach (f : Pat) := ae_supported_full_terminal_angular_bounds
    B hB M (fun s => terminalLabelFrame f.2 (β s)) O hO hM (terminalLabelFrame_smooth f.2 β O hβ)
    D hD C sec hpiv hF hr hX hZ hN (by simpa [RealChartSpace] using f.1.property) hn hmarks hbudget
  filter_upwards [ae_all_iff.mpr heach] with q hq
  dsimp only
  intro a ha hs hi hdim hsym hsingle hdouble hrank
  let s := (a,sec (q,a))
  let P := span ℝ (range (β s))
  obtain ⟨labels,hind,hP⟩ := exists_terminalLabelFrame (β s)
  let f : Pat := ⟨⟨finrank ℝ P,hdim⟩,labels⟩
  obtain ⟨hf,ht⟩ := hq f a ha hs hi hind hsym hsingle hdouble hrank
  refine ⟨hf,?_⟩
  change ∀ r<cut,AngularFailureBranchBound _ _ (terminalLabelFrame labels (β s)).range r _ at ht
  rwa [hP] at ht

end Raw

end CriticalEmbedding.SignedPencils.P03
