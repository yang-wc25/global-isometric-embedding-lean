import CriticalEmbedding.SignedPencils.P04.SpectralQuadraticHost
import CriticalEmbedding.SignedPencils.P03.WeakKernelContinuation

/-! # Continue the physical graph on the ambient ordinary host

Kernel graphs transport the two actual rows on the whole ordinary stratum.
The complex compatibility root is recentered on the physical pair of the
spectral mark. The Hessian interpolation fixes the given central Hessian.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P03
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise ComplexOrder Matrix

namespace CriticalEmbedding.SignedPencils.P04

variable {V S N P ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι] [DecidableEq ι]

/-- Central kernel rows are lifted over every nearby ordinary angular
point by the same actual Schur graph. The fields are smooth ambient
extensions even off the ordinary stratum. -/
theorem exists_ambient_ordinary_frames (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N)
    (ξ : P → StrongDual ℝ V) (x₀ : P) (hξ : ContDiff ℝ ∞ ξ)
    (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S)
    (hb : ∀ i, mixedStressPencil j C (ξ x₀) (b i) = 0)
    (hQ : ∀ i, Q i ∈ C.ker ∧ ∀ β, mixedStressCovector j (ξ x₀) β (Q i) = 0)
    (h₂ : finrank ℝ (mixedStressPencil j C (ξ x₀)).ker = 2) :
    ∃ r : P → Fin 2 → StrongDual ℝ V, ∃ L : P → Fin 2 → S,
      r x₀ = b ∧ L x₀ = Q ∧ ∀ᶠ x in 𝓝 x₀,
        (∀ i, ContDiffAt ℝ ∞ (fun y => r y i) x) ∧ (∀ i, ContDiffAt ℝ ∞ (fun y => L y i) x) ∧
        (finrank ℝ (mixedStressPencil j C (ξ x)).ker = 2 →
          (∀ i, mixedStressPencil j C (ξ x) (r x i) = 0) ∧
          ∀ i, L x i ∈ C.ker ∧ ∀ β, mixedStressCovector j (ξ x) β (L x i) = 0) := by
  let A := fun x => mixedStressRieszPencil j C (ξ x)
  let B := A x₀
  let b₀ : Fin 2 → B.ker := fun i => ⟨b i,by
    change b i ∈ (mixedStressRieszPencil j C (ξ x₀)).ker
    rw [mixedStressRieszPencil_ker]; exact hb i⟩
  let Q₀ : Fin 2 → B.rangeᗮ := fun i => ⟨⟨Q i,(hQ i).1⟩,by
    apply (B.range.mem_orthogonal _).mpr
    rintro _ ⟨β,rfl⟩
    calc
      ⟪B β,(⟨Q i,(hQ i).1⟩ : C.ker)⟫_ℝ = mixedStressCovector j (ξ x₀) β (Q i) :=
        InnerProductSpace.toDual_symm_apply
      _ = 0 := (hQ i).2 β⟩
  let r := fun x i => rankQKernelGraph B (A x) (b₀ i)
  let v := fun x i => schurCokernelGraph B (A x) (Q₀ i)
  let L := fun x i => (v x i : S)
  have hA : ContDiff ℝ ∞ A := by
    letI : AddCommGroup (StrongDual ℝ V) := Module.addCommMonoidToAddCommGroup ℝ
    letI : AddCommGroup (StrongDual ℝ V →L[ℝ] C.ker) := Module.addCommMonoidToAddCommGroup ℝ
    let L : StrongDual ℝ V →L[ℝ] (StrongDual ℝ V →L[ℝ] C.ker) :=
      LinearMap.toContinuousLinearMap (mixedStressRieszPencil j C).toLinearMap
    change ContDiff ℝ ∞ (L ∘ ξ)
    exact L.contDiff.comp hξ
  have hi : (rankQBlockA B B).IsInvertible := by rw [rankQBlockA_self]; exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hvers := (((rankQBlockA_contDiff B).continuous.comp hA.continuous).continuousAt (x := x₀)).eventually
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hi)
  refine ⟨r,L,funext fun i => by simp only [r,show A x₀ = B from rfl,openedKernelGraph_self]; rfl,
    funext fun i => by simp only [L,v,show A x₀ = B from rfl,schurCokernelGraph_self]; rfl,?_⟩
  filter_upwards [hvers] with x hx
  have hr (i : Fin 2) := schur_lifted_pair_smooth B A (fun _ => Q₀ i) (fun _ => b₀ i) x
    hA.contDiffAt contDiffAt_const contDiffAt_const hx
  refine ⟨fun i => (hr i).1,fun i => C.ker.subtypeL.contDiff.contDiffAt.comp x (hr i).2,?_⟩
  intro hx₂
  have hnull : finrank ℝ (A x).ker = finrank ℝ B.ker := by
    change finrank ℝ (mixedStressRieszPencil j C (ξ x)).ker = finrank ℝ (mixedStressRieszPencil j C (ξ x₀)).ker
    rw [mixedStressRieszPencil_ker,mixedStressRieszPencil_ker,hx₂,h₂]
  have hZ := schur_zero_of_same_kernel_finrank B (A x) hx hnull
  constructor
  · intro i
    change r x i ∈ (mixedStressPencil j C (ξ x)).ker
    rw [← mixedStressRieszPencil_ker]
    exact (rankQKernelGraph_mem_ker_iff B (A x) hx (b₀ i)).mpr (by simp [hZ])
  · intro i
    refine ⟨(v x i).property,?_⟩
    intro β
    have h : ⟪A x β,v x i⟫_ℝ = mixedStressCovector j (ξ x) β (L x i) := InnerProductSpace.toDual_symm_apply
    rw [← h,real_inner_comm,show v x i = schurCokernelGraph B (A x) (Q₀ i) by rfl,
      schurCokernelGraph_inner,schurCokernelProjection_apply_pencil _ _ hx,hZ]
    simp

private theorem real_positive_graph_test (H : Matrix ι ι ℂ) (hp : (phaseImaginaryWeight H).PosDef)
    (v : ι → ℝ) (hv : v ≠ 0) : 0 < imagGraphValue H v := by
  let z : ι → ℂ := fun i => (v i : ℂ)
  have hz : z ≠ 0 := by intro hh; exact hv (funext fun i => Complex.ofReal_eq_zero.mp (congrFun hh i))
  have h := hp.dotProduct_mulVec_pos hz
  have heq : star z ⬝ᵥ (phaseImaginaryWeight H *ᵥ z) = ((imagGraphValue H v : ℝ) : ℂ) := by
    simp [dotProduct,Matrix.mulVec,phaseImaginaryWeight,imagGraphValue,z,Pi.star_apply]
  rw [heq] at h
  exact Complex.zero_lt_real.mp h

/-- Given arbitrary smooth physical columns and a simple compatible root,
the continued positive graph can be anchored at any already elected Hessian
for those same columns. The signed spectrum is computed from that graph. -/
theorem exists_anchored_physical_spectrum (X F : P → (Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ)
    (x₀ : P) (H₀ : Matrix ι ι ℂ)
    (hX : ∀ i : Fin 2, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => X y (Pi.single i 1)) x)
    (hF : ∀ i : Fin 2, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => F y (Pi.single i 1)) x)
    (hbase :
      let b := fun i : Fin 2 => Pi.single i (1:ℝ)
      let U := physicalRightColumns (X x₀) b
      let T := physicalRightColumns (F x₀) b
      phaseCompatibilityMatrix U T = 0 ∧ (phaseRowGram U T 0 1).im ≠ 0 ∧ (phaseRowGram U T).PosDef ∧
        H₀.transpose = H₀ ∧ H₀ * U = T ∧ (phaseImaginaryWeight H₀).PosDef) :
    ∃ g : P → ℂ, ∃ H : P → Matrix ι ι ℂ, g x₀ = 0 ∧ H x₀ = H₀ ∧
      let b := fun i : Fin 2 => Pi.single i (1:ℝ)
      let U := fun x => rightChartColumns (physicalRightColumns (X x) b) (g x)
      let T := fun x => rightChartColumns (physicalRightColumns (F x) b) (g x)
      let Z := fun x => sqrtWeightedColumns (phaseImaginaryWeight (H x)) (U x)
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 x₀,
        ContDiffAt ℝ ∞ g x ∧ ‖g x‖ < 1 ∧ ContDiffAt ℝ ∞ H x ∧ (H x).transpose = H x ∧ H x * U x = T x ∧
        (phaseImaginaryWeight (H x)).PosDef ∧ phaseCompatibilityMatrix (U x) (T x) = 0 ∧ (phaseRowGram (U x) (T x)).PosDef ∧
        twoColumnGram (Z x) = phaseRowGram (U x) (T x) ∧
        c < spectralPlus (gramCross (Z x)) (gramDet (Z x)) ∧ c < |spectralMinus (gramCross (Z x)) (gramDet (Z x))| ∧
        ContDiffAt ℝ ∞ (fun x => spectralRatio (gramCross (Z x)) (gramDet (Z x))) x ∧
        ContDiffAt ℝ ∞ U x ∧ ContDiffAt ℝ ∞ T x := by
  let b : Fin 2 → (Fin 2 → ℝ) := fun i => Pi.single i (1:ℝ)
  obtain ⟨hΩ,hi,hT,hs,hm,hp⟩ := hbase
  obtain ⟨g,_,hg,hroots,_⟩ := exists_nearby_physical_root_spectrum X F b x₀ hX hF
    (congrFun (congrFun hΩ 0) 1) hi hT
  let U := fun x => rightChartColumns (physicalRightColumns (X x) b) (g x)
  let T := fun x => rightChartColumns (physicalRightColumns (F x) b) (g x)
  have hUb : U x₀ = physicalRightColumns (X x₀) b := by simp [U,hg,rightChartColumns]
  have hTb : T x₀ = physicalRightColumns (F x₀) b := by simp [T,hg,rightChartColumns]
  have hUs := hroots.mono fun _ hx => hx.2.2.1
  have hTs := hroots.mono fun _ hx => hx.2.2.2.1
  have his : ∀ᶠ x in 𝓝 x₀, (T x).transpose * U x = (U x).transpose * T x :=
    hroots.mono fun _ hx => (sub_eq_zero.mp hx.2.2.2.2.1).symm
  let rows := fun i => ((U x₀).col i,(T x₀).col i)
  have hG₀ : (markedPhaseGram rows).PosDef := by
    rw [show markedPhaseGram rows = phaseRowGram (U x₀) (T x₀) from markedPhaseGram_eq_matrix rows,hUb,hTb]
    exact hT
  obtain ⟨V₀,hV⟩ := exists_marked_position_pivot rows hG₀
  obtain ⟨H,hH₀,hHs⟩ := exists_smooth_positive_graph_on_pivot U T x₀ V₀ H₀ hUs hTs his hV hs
    (by simpa only [hUb,hTb] using hm) (real_positive_graph_test H₀ hp)
  let Z := fun x => sqrtWeightedColumns (phaseImaginaryWeight (H x)) (U x)
  have hphase : ∀ᶠ x in 𝓝 x₀, (H x).transpose = H x ∧ H x * U x = T x ∧
      (phaseImaginaryWeight (H x)).PosSemidef := hHs.mono fun x hx => ⟨hx.2.1,hx.2.2.1,(phaseImaginaryWeight_posDef_of_real_test
    (H x) hx.2.1 hx.2.2.2).posSemidef⟩
  have hGram : ∀ᶠ x in 𝓝 x₀, twoColumnGram (Z x) = phaseRowGram (U x) (T x) :=
    hphase.mono fun x hx => sqrtWeightedColumns_gram_eq_phaseRowGram _ _ _ hx.1 hx.2.1 hx.2.2
  let p := fun x => spectralPlus (gramCross (Z x)) (gramDet (Z x))
  let m := fun x => spectralMinus (gramCross (Z x)) (gramDet (Z x))
  have hc : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ p x ∧ ContDiffAt ℝ ∞ m x ∧
      ContDiffAt ℝ ∞ (fun y => spectralRatio (gramCross (Z y)) (gramDet (Z y))) x := by
    filter_upwards [hroots,hphase.eventually_nhds] with x hh hgerm
    obtain ⟨_,_,hUx,hTx,_,_,_,_,_,_,_,_,hdet,_⟩ := hh
    exact contDiffAt_physical_signed_spectrum_and_ratio U T H x hUx hTx hgerm hdet
  have hZG : (twoColumnGram (Z x₀)).PosDef := by rw [hGram.self_of_nhds,hUb,hTb]; exact hT
  obtain ⟨hpos,hneg,_⟩ := signed_gram_eigenvalues (Z x₀) hZG
  let c := min (p x₀) |m x₀| / 2
  have hmin : 0 < min (p x₀) |m x₀| := lt_min hpos (abs_pos.mpr hneg.ne)
  have hcp : ∀ᶠ x in 𝓝 x₀, c < p x := hc.self_of_nhds.1.continuousAt.eventually
    (Ioi_mem_nhds ((half_lt_self hmin).trans_le (min_le_left _ _)))
  have hcm : ∀ᶠ x in 𝓝 x₀, c < |m x| := hc.self_of_nhds.2.1.continuousAt.abs.eventually
    (Ioi_mem_nhds ((half_lt_self hmin).trans_le (min_le_right _ _)))
  refine ⟨g,H,hg,hH₀,c,half_pos hmin,?_⟩
  filter_upwards [hroots,hHs,hGram,hcp,hcm,hc] with x hr hh hG hcp hcm hreg
  obtain ⟨hg,hgsize,hUx,hTx,hΩ,_,_,_,_,_,hT,_⟩ := hr
  exact ⟨hg,hgsize,hh.1,hh.2.1,hh.2.2.1,phaseImaginaryWeight_posDef_of_real_test _ hh.2.1 hh.2.2.2,
    hΩ,hT,hG,hcp,hcm,hreg.2.2,hUx,hTx⟩

private def recenteredPhysicalTable (A : Fin 2 → Matrix ι (Fin 2) ℝ) (g : ℂ) :
    (Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ :=
  let U := rightChartColumns (openedRightTable A) g
  Fintype.linearCombination ℝ ![U.map Complex.re,U.map Complex.im]

private theorem recenteredPhysicalTable_columns (A : Fin 2 → Matrix ι (Fin 2) ℝ) (g : ℂ) :
    physicalRightColumns (recenteredPhysicalTable A g) (fun i : Fin 2 => Pi.single i 1) =
      rightChartColumns (openedRightTable A) g := by
  simp only [physicalRightColumns,recenteredPhysicalTable,Fintype.linearCombination_apply_single,one_smul]
  rfl

private theorem smooth_recenteredPhysicalTable (A : P → Fin 2 → Matrix ι (Fin 2) ℝ) (g : ℂ) (x : P)
    (h : ∀ ν, ContDiffAt ℝ ∞ (fun y => A y ν) x) (ν : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => recenteredPhysicalTable (A y) g (Pi.single ν 1)) x := by
  let Z := fun y => openedRightTable (A y)
  have hZ (i j) : ContDiffAt ℝ ∞ (fun y => Z y i j) x := by
    have h0 := contDiffAt_pi.mp (contDiffAt_pi.mp (h 0) i) j
    have h1 := contDiffAt_pi.mp (contDiffAt_pi.mp (h 1) i) j
    have he : (fun y => Z y i j) = fun y => ((A y 0 i j : ℝ) : ℂ) + ((A y 1 i j : ℝ) : ℂ)*Complex.I := by
      funext y
      apply Complex.ext <;> simp [Z,openedRightTable,physicalRightColumns,
        Fintype.linearCombination_apply_single,columnsOfRealImag]
    rw [he]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x h0).add ((Complex.ofRealCLM.contDiff.contDiffAt.comp x h1).mul contDiffAt_const)
  have hG (i j) : ContDiffAt ℝ ∞ (fun y => rightChartColumns (Z y) g i j) x :=
    (hZ i j).add (contDiffAt_const.mul (Complex.conjCLE.contDiff.contDiffAt.comp x (hZ i j)))
  simp only [recenteredPhysicalTable,Fintype.linearCombination_apply_single,one_smul]
  fin_cases ν <;> apply contDiffAt_pi.mpr <;> intro i <;> apply contDiffAt_pi.mpr <;> intro j
  · exact Complex.reCLM.contDiff.contDiffAt.comp x (hG i j)
  · exact Complex.imCLM.contDiff.contDiffAt.comp x (hG i j)

/-- The ambient ordinary neighborhood of an elected hit has a smooth
simple-root graph and an interpolating positive Hessian anchored at the
same central Gaussian. Its physical signed speeds have a single strict
floor, and the original quadratic-irrational value holds at the center. -/
def AmbientOrdinaryPhaseAt [FiniteDimensional ℝ P] (r : ℕ)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C.ker) (sign : ℝ) (x₀ : P)
    (right : P → Fin 2 → StrongDual ℝ V) (left : P → Fin 2 → S) (g₀ : ℂ) (g : P → ℂ)
    (H : P → Matrix ι ι ℂ) (q : ℚ) (c : ℝ) : Prop :=
      let ξ := fun x : P => chart (1,x)
      let tab := fun x ν => fullShapeJetTable j metric e (C,dC) (ξ x) (right x ν) (left x)
      let U := fun x => rightChartColumns (rightChartColumns (openedRightTable (fun ν => (tab x ν).1)) g₀) (g x)
      let T := fun x => rightChartColumns (rightChartColumns (openedRightTable (fun ν => (tab x ν).2)) g₀) (g x)
      let Z := fun x => sqrtWeightedColumns (phaseImaginaryWeight (H x)) (U x)
      let ratio := fun x => spectralRatio (gramCross (Z x)) (gramDet (Z x))
      AmbientOrdinaryJetHost r j C chart σ sign x₀ ∧ g x₀ = 0 ∧ 0 < c ∧
      ratio x₀ = quadraticSurd q ∧ OpenedScalarCorrection e (ξ x₀) (H x₀) (U x₀) (T x₀) ∧
      ∀ᶠ x in 𝓝 x₀, finrank ℝ (mixedStressPencil j C (ξ x)).ker = 2 →
        (∀ i, mixedStressPencil j C (ξ x) (right x i) = 0) ∧
        (∀ i, left x i ∈ C.ker ∧ ∀ β, mixedStressCovector j (ξ x) β (left x i) = 0) ∧
        0 < sign * mixedStressPencil j C (ξ x) (ξ x) σ ∧
        ContDiffAt ℝ ∞ g x ∧ ContDiffAt ℝ ∞ H x ∧ (H x).transpose = H x ∧ H x * U x = T x ∧
        (phaseImaginaryWeight (H x)).PosDef ∧ phaseCompatibilityMatrix (U x) (T x) = 0 ∧
        (phaseRowGram (U x) (T x)).PosDef ∧
        (∃ d : ℂ, HasDerivAt (physicalCompatibilityCurve (U x) (T x)) d 0 ∧ d ≠ 0) ∧
        c < spectralPlus (gramCross (Z x)) (gramDet (Z x)) ∧ c < |spectralMinus (gramCross (Z x)) (gramDet (Z x))| ∧
        ContDiffAt ℝ ∞ ratio x

theorem exists_ambient_phase_at_elected_rows [FiniteDimensional ℝ P] (r : ℕ)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q)
    (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V) (hC : Function.Surjective C)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C.ker) (sign : ℝ) (x₀ : P)
    (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S) (g₀ : ℂ) (H₀ : Matrix ι ι ℂ) (q : ℚ)
    (seed : OrdinarySpectralSeed r j metric C dC e chart σ sign x₀ b Q g₀ H₀ q) :
    ∃ right : P → Fin 2 → StrongDual ℝ V, ∃ left : P → Fin 2 → S, ∃ g : P → ℂ,
      ∃ H : P → Matrix ι ι ℂ, ∃ c : ℝ,
      right x₀ = b ∧ left x₀ = Q ∧ H x₀ = H₀ ∧
      (∀ i, ContinuousAt (fun y => right y i) x₀ ∧ ContinuousAt (fun y => left y i) x₀) ∧
      AmbientOrdinaryPhaseAt r j metric C dC e chart σ sign x₀ right left g₀ g H q c := by
  obtain ⟨hhost,h₂,hsg,hb,hQ,_,hΩ,hT,_,hdene,hhit,hgauss⟩ := seed
  let ξ := fun x : P => chart (1,x)
  have hsξ : ContDiff ℝ ∞ ξ := chart.contDiff.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨right,left,hr₀,hl₀,hgeom⟩ := exists_ambient_ordinary_frames j C ξ x₀ hsξ b Q hb hQ h₂
  let tab := fun x ν => fullShapeJetTable j metric e (C,dC) (ξ x) (right x ν) (left x)
  let X := fun x => recenteredPhysicalTable (fun ν => (tab x ν).1) g₀
  let F := fun x => recenteredPhysicalTable (fun ν => (tab x ν).2) g₀
  let b' : Fin 2 → (Fin 2 → ℝ) := fun i => Pi.single i (1:ℝ)
  let X₀ := physicalRightColumns (X x₀) b'
  let F₀ := physicalRightColumns (F x₀) b'
  have ht (ν : Fin 2) := hgeom.mono fun x hx => fullShapeJetTable_smooth j metric hm e (fun _ : P => C)
    (fun _ : P => dC) ξ (fun y => right y ν) left x hC contDiffAt_const contDiffAt_const hsξ.contDiffAt
    (hx.1 ν) hx.2.1
  have hX (i : Fin 2) : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => X y (b' i)) x := by
    filter_upwards [eventually_all.2 ht] with x hx
    exact smooth_recenteredPhysicalTable _ g₀ x (fun ν => (hx ν).1) i
  have hF (i : Fin 2) : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => F y (b' i)) x := by
    filter_upwards [eventually_all.2 ht] with x hx
    exact smooth_recenteredPhysicalTable _ g₀ x (fun ν => (hx ν).2) i
  let tab₀ := fun ν => fullShapeJetTable j metric e (C,dC) (ξ x₀) (b ν) Q
  have hx0 : X₀ = rightChartColumns (openedRightTable (fun ν => (tab₀ ν).1)) g₀ := by
    simp only [X₀,X,b',recenteredPhysicalTable_columns,tab,hr₀,hl₀,tab₀]
  have hf0 : F₀ = rightChartColumns (openedRightTable (fun ν => (tab₀ ν).2)) g₀ := by
    simp only [F₀,F,b',recenteredPhysicalTable_columns,tab,hr₀,hl₀,tab₀]
  have hi : (phaseRowGram X₀ F₀ 0 1).im ≠ 0 := by
    rw [hx0,hf0]
    intro hz
    apply hdene
    change ((-4 * (phaseRowGram
      (rightChartColumns (openedRightTable (fun ν => (tab₀ ν).1)) g₀)
      (rightChartColumns (openedRightTable (fun ν => (tab₀ ν).2)) g₀) 0 1).im : ℝ) : ℂ) = 0
    rw [hz,mul_zero,Complex.ofReal_zero]
  have hseed : phaseCompatibilityMatrix X₀ F₀ = 0 ∧ (phaseRowGram X₀ F₀ 0 1).im ≠ 0 ∧
      (phaseRowGram X₀ F₀).PosDef ∧ H₀.transpose = H₀ ∧ H₀ * X₀ = F₀ ∧ (phaseImaginaryWeight H₀).PosDef := by
    refine ⟨?_,hi,?_,hgauss.1,?_,hgauss.2.2.1⟩ <;> rw [hx0,hf0]
    · exact hΩ
    · exact hT
    · exact hgauss.2.1
  obtain ⟨g,H,hg₀,hH₀,c,hc,hcont⟩ := exists_anchored_physical_spectrum X F x₀ H₀ hX hF hseed
  let U := fun x => rightChartColumns (physicalRightColumns (X x) b') (g x)
  let T := fun x => rightChartColumns (physicalRightColumns (F x) b') (g x)
  have hU₀ : U x₀ = X₀ := by simp [U,X₀,hg₀,rightChartColumns]
  have hT₀ : T x₀ = F₀ := by simp [T,F₀,hg₀,rightChartColumns]
  have hsgnear : ∀ᶠ x in 𝓝 x₀, 0 < sign * mixedStressPencil j C (ξ x) (ξ x) σ := by
    have h : Continuous (fun x => sign * mixedStressPencil j C (ξ x) (ξ x) σ) :=
      continuous_const.mul ((((mixedStressAngularPencil j C).continuous.comp hsξ.continuous).clm_apply
      hsξ.continuous).clm_apply continuous_const)
    exact h.continuousAt.eventually (Ioi_mem_nhds hsg)
  have hcols : ContinuousAt U x₀ ∧ ContinuousAt T x₀ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hU,hT⟩ := hcont.self_of_nhds
    exact ⟨hU.continuousAt,hT.continuousAt⟩
  have hpair : Continuous (fun v : Matrix ι (Fin 2) ℂ × Matrix ι (Fin 2) ℂ =>
      (phaseRowGram v.1 v.2 0 1).im) := by
    let T := fun v : Matrix ι (Fin 2) ℂ × Matrix ι (Fin 2) ℂ => phaseRowGram v.1 v.2
    have hT : Continuous T := by
      dsimp only [T,phaseRowGram]
      fun_prop
    exact Complex.continuous_im.comp (hT.matrix_elem 0 1)
  have hi' := (hpair.continuousAt.comp (hcols.1.prodMk hcols.2)).eventually_ne
    (show (phaseRowGram (U x₀) (T x₀) 0 1).im ≠ 0 by simpa only [hU₀,hT₀] using hi)
  refine ⟨right,left,g,H,c,hr₀,hl₀,hH₀,fun i => ⟨(hgeom.self_of_nhds.1 i).continuousAt,
    (hgeom.self_of_nhds.2.1 i).continuousAt⟩,hhost,hg₀,hc,?_,?_,?_⟩
  · simpa only [tab,hr₀,hl₀,hg₀,rightChartColumns,zero_smul,add_zero,hH₀] using hhit
  · simpa only [tab,hr₀,hl₀,hg₀,rightChartColumns,zero_smul,add_zero,hH₀] using hgauss
  · filter_upwards [hgeom,hcont,hsgnear,hi'] with x hx hy hs hi
    intro hr
    obtain ⟨hg,_,hH,hsym,heval,hB,hΩ,hT,_,hp,hm,hratio,_,_⟩ := hy
    obtain ⟨hd,hn⟩ := simple_root_at_recentered_columns (U x) (T x) hΩ hi
    simp only [U,T,X,F,b',recenteredPhysicalTable_columns,tab] at hd hn heval hΩ hT hp hm hratio
    exact ⟨(hx.2.2 hr).1,(hx.2.2 hr).2,hs,hg,hH,hsym,heval,hB,hΩ,hT,⟨_,hd,hn⟩,hp,hm,hratio⟩

theorem exists_same_phase_on_ambient_ordinary_host [FiniteDimensional ℝ P] (r : ℕ)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q)
    (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V) (hC : Function.Surjective C)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C.ker) (sign : ℝ) (x₀ : P)
    (hit : OrdinarySpectralQuadraticHit r j metric C dC e chart σ sign x₀) :
    ∃ right : P → Fin 2 → StrongDual ℝ V, ∃ left : P → Fin 2 → S, ∃ g₀ : ℂ, ∃ g : P → ℂ,
      ∃ H : P → Matrix ι ι ℂ, ∃ q : ℚ, ∃ c : ℝ,
      let ξ := fun x : P => chart (1,x)
      let tab := fun x ν => fullShapeJetTable j metric e (C,dC) (ξ x) (right x ν) (left x)
      let U := fun x => rightChartColumns (rightChartColumns (openedRightTable (fun ν => (tab x ν).1)) g₀) (g x)
      let T := fun x => rightChartColumns (rightChartColumns (openedRightTable (fun ν => (tab x ν).2)) g₀) (g x)
      let Z := fun x => sqrtWeightedColumns (phaseImaginaryWeight (H x)) (U x)
      let ratio := fun x => spectralRatio (gramCross (Z x)) (gramDet (Z x))
      AmbientOrdinaryJetHost r j C chart σ sign x₀ ∧ g x₀ = 0 ∧ 0 < c ∧
      ratio x₀ = quadraticSurd q ∧ OpenedScalarCorrection e (ξ x₀) (H x₀) (U x₀) (T x₀) ∧
      ∀ᶠ x in 𝓝 x₀, finrank ℝ (mixedStressPencil j C (ξ x)).ker = 2 →
        (∀ i, mixedStressPencil j C (ξ x) (right x i) = 0) ∧
        (∀ i, left x i ∈ C.ker ∧ ∀ β, mixedStressCovector j (ξ x) β (left x i) = 0) ∧
        0 < sign * mixedStressPencil j C (ξ x) (ξ x) σ ∧
        ContDiffAt ℝ ∞ g x ∧ ContDiffAt ℝ ∞ H x ∧ (H x).transpose = H x ∧ H x * U x = T x ∧
        (phaseImaginaryWeight (H x)).PosDef ∧ phaseCompatibilityMatrix (U x) (T x) = 0 ∧
        (phaseRowGram (U x) (T x)).PosDef ∧
        (∃ d : ℂ, HasDerivAt (physicalCompatibilityCurve (U x) (T x)) d 0 ∧ d ≠ 0) ∧
        c < spectralPlus (gramCross (Z x)) (gramDet (Z x)) ∧ c < |spectralMinus (gramCross (Z x)) (gramDet (Z x))| ∧
        ContDiffAt ℝ ∞ ratio x := by
  obtain ⟨b,Q,g₀,H₀,q,hs⟩ := hit
  obtain ⟨right,left,g,H,c,_,_,_,_,h⟩ :=
    exists_ambient_phase_at_elected_rows r j metric hm C dC e hC chart σ sign x₀ b Q g₀ H₀ q hs
  exact ⟨right,left,g₀,g,H,q,c,h⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_ambient_ordinary_frames
#print axioms CriticalEmbedding.SignedPencils.P04.exists_same_phase_on_ambient_ordinary_host

