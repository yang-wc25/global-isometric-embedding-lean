import CriticalEmbedding.SignedPencils.P04.PhysicalShapePhaseWindow
import CriticalEmbedding.SignedPencils.P04.OrdinaryFrameRatio

/-! # Joint frames on the actual native ordinary shape family

The upper shape pivot identifies the stress spaces. The ordinary pencil
pivot then lifts the two right and left rows over the entire physical
parameter and angular coordinate. At every ordinary point its Schur
remainder vanishes, giving the full moving null equations.
-/

noncomputable section
open Set Filter Topology Module Submodule Matrix GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Coefficients.Continuation
open scoped Matrix.Norms.Elementwise ContDiff InnerProductSpace ComplexOrder

namespace CriticalEmbedding.SignedPencils.P04

variable {V S F Y ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι] [DecidableEq ι]

theorem exists_frames_on_native_shape (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C : Y → S →L[ℝ] F) (ξ : Y → StrongDual ℝ V) (o : Y) (hon : Function.Surjective (C o))
    (hs : ∀ᶠ y in 𝓝 o, ContDiffAt ℝ ∞ C y ∧ ContDiffAt ℝ ∞ ξ y)
    (h₂ : ∀ᶠ y in 𝓝 o, finrank ℝ (mixedStressPencil j (C y) (ξ y)).ker = 2)
    (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S)
    (hb : ∀ i, mixedStressPencil j (C o) (ξ o) (b i) = 0)
    (hQ : ∀ i, Q i ∈ (C o).ker ∧ ∀ v, mixedStressCovector j (ξ o) v (Q i) = 0) :
    ∃ r : Y → Fin 2 → StrongDual ℝ V, ∃ l : Y → Fin 2 → S,
      r o = b ∧ l o = Q ∧ ∀ᶠ y in 𝓝 o, Function.Surjective (C y) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun x => r x i) y ∧ ContDiffAt ℝ ∞ (fun x => l x i) y) ∧
        (∀ i, mixedStressPencil j (C y) (ξ y) (r y i) = 0) ∧
        ∀ i, l y i ∈ (C y).ker ∧ ∀ v, mixedStressCovector j (ξ y) v (l y i) = 0 := by
  let C₀ := C o
  let B := mixedStressRieszPencil j C₀ (ξ o)
  let A := fun y => shapeTrivializedPencil j C₀ (C y) (ξ y)
  have hA₀ : A o = B := shapeTrivializedPencil_self j C₀ (ξ o)
  let b₀ : Fin 2 → B.ker := fun i => ⟨b i,by
    change b i ∈ (mixedStressRieszPencil j C₀ (ξ o)).ker
    rw [mixedStressRieszPencil_ker]
    exact hb i⟩
  let Q₀ : Fin 2 → B.rangeᗮ := fun i => ⟨⟨Q i,(hQ i).1⟩,by
    apply (B.range.mem_orthogonal _).mpr
    rintro _ ⟨v,rfl⟩
    exact (show ⟪B v,(⟨Q i,(hQ i).1⟩ : C₀.ker)⟫_ℝ = mixedStressCovector j (ξ o) v (Q i) from
      InnerProductSpace.toDual_symm_apply).trans ((hQ i).2 v)⟩
  let r := fun y i => rankQKernelGraph B (A y) (b₀ i)
  let q := fun y i => schurCokernelGraph B (A y) (Q₀ i)
  let l := fun y i => rankQKernelGraph C₀ (C y) (q y i)
  have hi : (rankQBlockA C₀ C₀).IsInvertible := by rw [rankQBlockA_self]; exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hj : (rankQBlockA B B).IsInvertible := by rw [rankQBlockA_self]; exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hC := hs.self_of_nhds.1.continuousAt
  have hc := ((rankQBlockA_contDiff C₀).continuous.continuousAt.comp hC).eventually
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hi)
  have hA : ∀ᶠ y in 𝓝 o, ContDiffAt ℝ ∞ A y := by
    filter_upwards [hs,hc] with y h hp
    exact (shapeTrivializedPencil_smooth j C₀ (C y) hp (ξ y)).comp y (h.1.prodMk h.2)
  have hp₀ : (rankQBlockA B (A o)).IsInvertible := hA₀.symm ▸ hj
  have hp := ((rankQBlockA_contDiff B).continuous.continuousAt.comp hA.self_of_nhds.continuousAt).eventually
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hp₀)
  have hBdim : finrank ℝ B.ker = 2 := by
    change finrank ℝ (mixedStressRieszPencil j C₀ (ξ o)).ker = 2
    rw [mixedStressRieszPencil_ker]
    exact h₂.self_of_nhds
  refine ⟨r,l,funext fun i => by simp only [r,hA₀,openedKernelGraph_self]; rfl,
    funext fun i => by simp only [l,q,hA₀,schurCokernelGraph_self,show C o = C₀ from rfl,openedKernelGraph_self]; rfl,?_⟩
  filter_upwards [hC.eventually (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds hon),
    hs,hA,hc,hp,h₂] with y hCy h hy hpc hpa hd
  have hk := shapeTrivializedPencil_ker j C₀ (C y) hon hpc (ξ y)
  have hZ := schur_zero_of_same_kernel_finrank B (A y) hpa
    (show finrank ℝ (A y).ker = finrank ℝ B.ker by rw [show (A y).ker = _ from hk,hd,hBdim])
  have hrl (i) := schur_lifted_pair_smooth B A (fun _ => Q₀ i) (fun _ => b₀ i) y hy
    contDiffAt_const contDiffAt_const hpa
  refine ⟨hCy,fun i => ⟨(hrl i).1,((schur_graphs_smooth_at_pivot C₀ (C y) hpc).1.comp y h.1).clm_apply
    (hrl i).2⟩,?_,?_⟩
  · intro i
    change r y i ∈ (mixedStressPencil j (C y) (ξ y)).ker
    rw [← hk]
    exact (rankQKernelGraph_mem_ker_iff B (A y) hpa (b₀ i)).mpr (by simp [hZ])
  · intro i
    have him := shape_kernel_graph_range C₀ (C y) hon hpc
    refine ⟨him ▸ ⟨q y i,rfl⟩,?_⟩
    intro v
    rw [show l y i = rankQKernelGraph C₀ (C y) (q y i) from rfl,← shapeTrivializedPencil_read,real_inner_comm]
    change ⟪schurCokernelGraph B (A y) (Q₀ i),A y v⟫_ℝ = 0
    rw [schurCokernelGraph_inner,schurCokernelProjection_apply_pencil _ _ hpa,hZ]
    simp

/-- The two matrices are the readings on the displayed pair and stresses
of the displayed full jet, with the final compatibility root incorporated
in the real right pair. -/
def nativePhysicalPair (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ V) (C : S →L[ℝ] F) (D : V →L[ℝ] S →L[ℝ] F)
    (ξ : StrongDual ℝ V) (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S) :
    Matrix ι (Fin 2) ℂ × Matrix ι (Fin 2) ℂ :=
  let tab := fun i => fullShapeJetTable j metric e (C,D) ξ (b i) Q
  (openedRightTable (fun i => (tab i).1),openedRightTable (fun i => (tab i).2))

def nativePhysicalRatio (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ V) (C : S →L[ℝ] F) (D : V →L[ℝ] S →L[ℝ] F)
    (ξ : StrongDual ℝ V) (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S) (H : Matrix ι ι ℂ) : ℝ :=
  let Z := sqrtWeightedColumns (phaseImaginaryWeight H) (nativePhysicalPair j metric e C D ξ b Q).1
  spectralRatio (gramCross Z) (gramDet Z)

/-- The simple compatible graph varies on the whole native chart,
including changes of the full shape. Both physical speeds and their ratio
are read from its positive Hessian and the full material jet. -/
theorem realRowsOfChart_contDiffAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (b : Y → Fin 2 → W) (g : Y → ℂ) (y : Y)
    (hb : ∀ i, ContDiffAt ℝ ∞ (fun x => b x i) y) (hg : ContDiffAt ℝ ∞ g y) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun x => realRowsOfChart (b x) (g x) i) y := by
  have hre := Complex.reCLM.contDiff.contDiffAt.comp y hg
  have him := Complex.imCLM.contDiff.contDiffAt.comp y hg
  fin_cases i
  · exact ((contDiffAt_const.add hre).smul (hb 0)).add (him.smul (hb 1))
  · exact (him.smul (hb 0)).add ((contDiffAt_const.sub hre).smul (hb 1))

/-- The original anchored construction retains the smoothness of its
actual right and left families, including the compatibility correction. -/
theorem exists_smooth_anchored_native_shape_spectrum (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C : Y → S →L[ℝ] F) (D : Y → V →L[ℝ] S →L[ℝ] F) (ξ : Y → StrongDual ℝ V)
    (o : Y) (hon : Function.Surjective (C o))
    (hs : ∀ᶠ y in 𝓝 o, ContDiffAt ℝ ∞ C y ∧ ContDiffAt ℝ ∞ D y ∧ ContDiffAt ℝ ∞ ξ y)
    (h₂ : ∀ᶠ y in 𝓝 o, finrank ℝ (mixedStressPencil j (C y) (ξ y)).ker = 2)
    (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S) (H₀ : Matrix ι ι ℂ)
    (hb : ∀ i, mixedStressPencil j (C o) (ξ o) (b i) = 0)
    (hQ : ∀ i, Q i ∈ (C o).ker ∧ ∀ v, mixedStressCovector j (ξ o) v (Q i) = 0)
    (hseed :
      let T := nativePhysicalPair j metric e (C o) (D o) (ξ o) b Q
      phaseCompatibilityMatrix T.1 T.2 = 0 ∧ (phaseRowGram T.1 T.2 0 1).im ≠ 0 ∧ (phaseRowGram T.1 T.2).PosDef ∧
        H₀.transpose = H₀ ∧ H₀*T.1 = T.2 ∧ (phaseImaginaryWeight H₀).PosDef) :
    ∃ r : Y → Fin 2 → StrongDual ℝ V, ∃ l : Y → Fin 2 → S, ∃ H : Y → Matrix ι ι ℂ,
      r o = b ∧ l o = Q ∧ H o = H₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 o,
      let pair := nativePhysicalPair j metric e (C y) (D y) (ξ y) (r y) (l y)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (H y)) pair.1
      (∀ i, ContDiffAt ℝ ∞ (fun z => r z i) y ∧ ContDiffAt ℝ ∞ (fun z => l z i) y) ∧
        (∀ i, mixedStressPencil j (C y) (ξ y) (r y i) = 0) ∧
        (∀ i, l y i ∈ (C y).ker ∧ ∀ v, mixedStressCovector j (ξ y) v (l y i) = 0) ∧
        ContDiffAt ℝ ∞ H y ∧ (H y).transpose = H y ∧ H y * pair.1 = pair.2 ∧
        (phaseImaginaryWeight (H y)).PosDef ∧ phaseCompatibilityMatrix pair.1 pair.2 = 0 ∧
        (phaseRowGram pair.1 pair.2).PosDef ∧ twoColumnGram W = phaseRowGram pair.1 pair.2 ∧
        c < spectralPlus (gramCross W) (gramDet W) ∧ c < |spectralMinus (gramCross W) (gramDet W)| ∧
        ContDiffAt ℝ ∞ (fun z => nativePhysicalRatio j metric e (C z) (D z) (ξ z) (r z) (l z) (H z)) y := by
  obtain ⟨r,l,hr,hl,hGeo⟩ := exists_frames_on_native_shape j C ξ o hon
    (hs.mono fun _ h => ⟨h.1,h.2.2⟩) h₂ b Q hb hQ
  let tab := fun y i => fullShapeJetTable j metric e (C y,D y) (ξ y) (r y i) (l y)
  let X := fun y => Fintype.linearCombination ℝ (fun i => (tab y i).1)
  let Fm := fun y => Fintype.linearCombination ℝ (fun i => (tab y i).2)
  have htab (i : Fin 2) : ∀ᶠ y in 𝓝 o, ContDiffAt ℝ ∞ (fun z => (tab z i).1) y ∧
      ContDiffAt ℝ ∞ (fun z => (tab z i).2) y := by
    filter_upwards [hs,hGeo] with y h hg
    exact fullShapeJetTable_smooth j metric hm e C D ξ (fun z => r z i) l y hg.1 h.1 h.2.1 h.2.2
      (hg.2.1 i).1 (fun k => (hg.2.1 k).2)
  have hh := exists_anchored_physical_spectrum X Fm o H₀
    (fun i => (htab i).mono fun y h => by simpa only [X,Fintype.linearCombination_apply_single,one_smul] using h.1)
    (fun i => (htab i).mono fun y h => by simpa only [Fm,Fintype.linearCombination_apply_single,one_smul] using h.2)
    (by simpa only [X,Fm,tab,hr,hl,nativePhysicalPair,openedRightTable] using hseed)
  obtain ⟨g,H,hg,hH,c,hc,hphase⟩ := hh
  let r' := fun y => realRowsOfChart (r y) (g y)
  have tbl (y) : nativePhysicalPair j metric e (C y) (D y) (ξ y) (r' y) (l y) =
      (rightChartColumns (physicalRightColumns (X y) (fun i : Fin 2 => Pi.single i (1:ℝ))) (g y),
       rightChartColumns (physicalRightColumns (Fm y) (fun i : Fin 2 => Pi.single i (1:ℝ))) (g y)) :=
    Prod.ext (opened_fullShapeJetTable_chart j metric (C y) (D y) e (ξ y) (r y) (l y) (g y)).1
      (opened_fullShapeJetTable_chart j metric (C y) (D y) e (ξ y) (r y) (l y) (g y)).2
  refine ⟨r',l,H,by simp only [r',hg,realRowsOfChart_zero,hr],hl,hH,c,hc,?_⟩
  filter_upwards [hGeo,hphase] with y hG hP
  obtain ⟨hg',_,hHs,hHt,hHU,hpos,hΩ,hgram,heq,hp,hn,hR,_,_⟩ := hP
  have hcR (i) := realRowsOfChart_contDiffAt r g y (fun k => (hG.2.1 k).1) hg' i
  have hrK (i) : r' y i ∈ (mixedStressPencil j (C y) (ξ y)).ker :=
    realRowsOfChart_mem _ _ _ (fun k => hG.2.2.1 k) i
  refine ⟨fun i => ⟨hcR i,(hG.2.1 i).2⟩,hrK,hG.2.2.2,hHs,hHt,?_,hpos,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [nativePhysicalRatio,tbl] <;> assumption

/-- The continuous public interface is a projection of the same smooth
families, with no second selection. -/
theorem exists_anchored_native_shape_spectrum (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C : Y → S →L[ℝ] F) (D : Y → V →L[ℝ] S →L[ℝ] F) (ξ : Y → StrongDual ℝ V)
    (o : Y) (hon : Function.Surjective (C o))
    (hs : ∀ᶠ y in 𝓝 o, ContDiffAt ℝ ∞ C y ∧ ContDiffAt ℝ ∞ D y ∧ ContDiffAt ℝ ∞ ξ y)
    (h₂ : ∀ᶠ y in 𝓝 o, finrank ℝ (mixedStressPencil j (C y) (ξ y)).ker = 2)
    (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S) (H₀ : Matrix ι ι ℂ)
    (hb : ∀ i, mixedStressPencil j (C o) (ξ o) (b i) = 0)
    (hQ : ∀ i, Q i ∈ (C o).ker ∧ ∀ v, mixedStressCovector j (ξ o) v (Q i) = 0)
    (hseed :
      let T := nativePhysicalPair j metric e (C o) (D o) (ξ o) b Q
      phaseCompatibilityMatrix T.1 T.2 = 0 ∧ (phaseRowGram T.1 T.2 0 1).im ≠ 0 ∧ (phaseRowGram T.1 T.2).PosDef ∧
        H₀.transpose = H₀ ∧ H₀*T.1 = T.2 ∧ (phaseImaginaryWeight H₀).PosDef) :
    ∃ r : Y → Fin 2 → StrongDual ℝ V, ∃ l : Y → Fin 2 → S, ∃ H : Y → Matrix ι ι ℂ,
      r o = b ∧ l o = Q ∧ H o = H₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 o,
      let pair := nativePhysicalPair j metric e (C y) (D y) (ξ y) (r y) (l y)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (H y)) pair.1
      (∀ i, ContinuousAt (fun z => r z i) y ∧ ContinuousAt (fun z => l z i) y) ∧
        (∀ i, mixedStressPencil j (C y) (ξ y) (r y i) = 0) ∧
        (∀ i, l y i ∈ (C y).ker ∧ ∀ v, mixedStressCovector j (ξ y) v (l y i) = 0) ∧
        ContDiffAt ℝ ∞ H y ∧ (H y).transpose = H y ∧ H y * pair.1 = pair.2 ∧
        (phaseImaginaryWeight (H y)).PosDef ∧ phaseCompatibilityMatrix pair.1 pair.2 = 0 ∧
        (phaseRowGram pair.1 pair.2).PosDef ∧ twoColumnGram W = phaseRowGram pair.1 pair.2 ∧
        c < spectralPlus (gramCross W) (gramDet W) ∧ c < |spectralMinus (gramCross W) (gramDet W)| ∧
        ContDiffAt ℝ ∞ (fun z => nativePhysicalRatio j metric e (C z) (D z) (ξ z) (r z) (l z) (H z)) y := by
  obtain ⟨r,l,H,hr,hl,hH,c,hc,hgood⟩ := exists_smooth_anchored_native_shape_spectrum
    j metric hm e C D ξ o hon hs h₂ b Q H₀ hb hQ hseed
  refine ⟨r,l,H,hr,hl,hH,c,hc,?_⟩
  filter_upwards [hgood] with y hy
  exact ⟨fun i => ⟨(hy.1 i).1.continuousAt,(hy.1 i).2.continuousAt⟩,hy.2⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_frames_on_native_shape

#print axioms CriticalEmbedding.SignedPencils.P04.exists_anchored_native_shape_spectrum

#print axioms CriticalEmbedding.SignedPencils.P04.exists_smooth_anchored_native_shape_spectrum
