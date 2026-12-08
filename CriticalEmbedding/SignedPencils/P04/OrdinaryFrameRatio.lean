import CriticalEmbedding.SignedPencils.P04.PhysicalRatioReframing

/-! # Recover the changes of actual ordinary right and left frames

The coefficients of two genuine bases of a moving two-plane are solved
from two fixed ambient dual readings. At a common center the resulting
matrix is the identity. The symplectic simple-root equation then compares
the ratio of any two smooth physical choices on the ordinary angular curve.
-/

noncomputable section
open Filter Topology Set Module GlobalEmbedding.Paper
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Phase1
open scoped ContDiff Matrix ComplexConjugate InnerProductSpace Matrix.Norms.Elementwise ComplexOrder

namespace CriticalEmbedding.SignedPencils.P04

private def solveRealPair (M : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(M 1 1*a 0-M 0 1*a 1)/M.det,(M 0 0*a 1-M 1 0*a 0)/M.det]

private theorem solveRealPair_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0) (a : Fin 2 → ℝ) :
    solveRealPair M (M *ᵥ a) = a := by
  funext i
  fin_cases i <;> simp only [solveRealPair,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · change (M 1 1*(M 0 0*a 0+M 0 1*a 1)-M 0 1*(M 1 0*a 0+M 1 1*a 1))/M.det = a 0
    apply (div_eq_iff hM).mpr
    rw [Matrix.det_fin_two]
    ring
  · change (M 0 0*(M 1 0*a 0+M 1 1*a 1)-M 1 0*(M 0 0*a 0+M 0 1*a 1))/M.det = a 1
    apply (div_eq_iff hM).mpr
    rw [Matrix.det_fin_two]
    ring

private theorem two_matrix_det_continuousAt {D : Type*} [TopologicalSpace D]
    {F : D → Matrix (Fin 2) (Fin 2) ℝ} {t : D} (hF : ContinuousAt F t) :
    ContinuousAt (fun x => (F x).det) t := by
  have h (i j : Fin 2) := continuousAt_pi.mp (continuousAt_pi.mp hF i) j
  simpa only [Matrix.det_fin_two,Pi.mul_def,Pi.sub_def] using
    ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

/-- Compute rather than assume the transition matrix of two real frames in
the same true two-plane. All coordinates are continuous at the reference
mark and its orientation therefore persists near that mark. -/
theorem exists_real_transition_on_two_planes {E D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace D]
    (v w : D → Fin 2 → E) (t₀ : D) (href : w t₀ = v t₀) (hind : LinearIndependent ℝ (v t₀))
    (hv : ∀ i, ContinuousAt (fun t => v t i) t₀) (hw : ∀ i, ContinuousAt (fun t => w t i) t₀)
    (hplane : ∀ᶠ t in 𝓝 t₀, ∃ K : Submodule ℝ E, finrank ℝ K = 2 ∧
      (∀ i, v t i ∈ K) ∧ ∀ i, w t i ∈ K) :
    ∃ L : D → Matrix (Fin 2) (Fin 2) ℝ, L t₀ = 1 ∧ ContinuousAt L t₀ ∧
      ∀ᶠ t in 𝓝 t₀, 0 < (L t).det ∧ ∀ i, w t i = ∑ k, L t k i • v t k := by
  let V := fun t => Fintype.linearCombination ℝ (v t)
  have hinj : Function.Injective (V t₀) := linearIndependent_iff_injective_fintypeLinearCombination.mp hind
  obtain ⟨read,hread⟩ := (V t₀).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let M : D → Matrix (Fin 2) (Fin 2) ℝ := fun t i k => read (v t k) i
  let N : D → Matrix (Fin 2) (Fin 2) ℝ := fun t i k => read (w t k) i
  let L : D → Matrix (Fin 2) (Fin 2) ℝ := fun t i k => solveRealPair (M t) ((N t).col k) i
  have hVM (t : D) (z : Fin 2 → ℝ) : read (V t z) = (M t) *ᵥ z := by
    ext i
    simp [V,M,Fintype.linearCombination_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,add_comm,mul_comm]
  have hM₀ : M t₀ = 1 := by
    ext i k
    have he := congrArg (fun A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) => A (Pi.single k 1) i) hread
    by_cases hik : i = k
    · subst k
      simpa [M,V,Fintype.linearCombination_apply_single,Matrix.one_apply,Pi.single_apply] using he
    · simpa [M,V,Fintype.linearCombination_apply_single,Matrix.one_apply,Pi.single_apply,
        hik,Ne.symm hik] using he
  have hN₀ : N t₀ = 1 := by simpa [N,href,M] using hM₀
  have hL₀ : L t₀ = 1 := by
    ext i k
    simp only [L,hM₀,hN₀]
    fin_cases i <;> fin_cases k <;> norm_num [solveRealPair,Matrix.one_apply,Matrix.col_apply]
  have hM : ContinuousAt M t₀ := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k =>
    (continuous_apply i).continuousAt.comp (read.toContinuousLinearMap.continuous.continuousAt.comp (hv k))
  have hN : ContinuousAt N t₀ := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k =>
    (continuous_apply i).continuousAt.comp (read.toContinuousLinearMap.continuous.continuousAt.comp (hw k))
  have hd : (M t₀).det ≠ 0 := by simp [hM₀]
  have hnum (i k) := continuousAt_pi.mp (continuousAt_pi.mp hM i) k
  have hden (i k) := continuousAt_pi.mp (continuousAt_pi.mp hN i) k
  have hl : ContinuousAt L t₀ := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro k
    fin_cases i
    · exact (((hnum 1 1).mul (hden 0 k)).sub ((hnum 0 1).mul (hden 1 k))).div (two_matrix_det_continuousAt hM) hd
    · exact (((hnum 0 0).mul (hden 1 k)).sub ((hnum 1 0).mul (hden 0 k))).div (two_matrix_det_continuousAt hM) hd
  have horient := (two_matrix_det_continuousAt hl).eventually (Ioi_mem_nhds (show 0 < (L t₀).det by simp [hL₀]))
  refine ⟨L,hL₀,hl,?_⟩
  filter_upwards [horient,(two_matrix_det_continuousAt hM).eventually_ne hd,hplane] with t ht hMt hK
  obtain ⟨K,hkdim,hvin,hwin⟩ := hK
  have hVi : Function.Injective (V t) := by
    intro a b h
    have hh := congrArg (fun x => solveRealPair (M t) (read x)) h
    simpa only [hVM,solveRealPair_mulVec _ hMt] using hh
  have hVi' : LinearIndependent ℝ (v t) := linearIndependent_iff_injective_fintypeLinearCombination.mpr hVi
  have hspan : (V t).range = K := by
    rw [show (V t).range = Submodule.span ℝ (Set.range (v t)) from Fintype.range_linearCombination ℝ _]
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hvin i))
    rw [finrank_span_eq_card hVi',Fintype.card_fin,hkdim]
  refine ⟨ht,?_⟩
  intro i
  obtain ⟨a,ha⟩ := show w t i ∈ (V t).range by rw [hspan]; exact hwin i
  have hLi : (fun k => L t k i) = a := by
    change solveRealPair (M t) (read (w t i)) = a
    rw [← ha,hVM,solveRealPair_mulVec _ hMt]
  change w t i = V t (fun k => L t k i)
  rw [hLi,ha]

variable {E W ι : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]

/-- Encode real position or covector readings in the selected complex
right direction and the two actual real left stress vectors. -/
def physicalFrameTable (A : ι → E →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b : Fin 2 → E) (q : Fin 2 → W) :
    Matrix ι (Fin 2) ℂ :=
  columnsOfRealImag (fun i k => A i (b 0) (q k)) (fun i k => A i (b 1) (q k))

/-- The complex-linear and conjugate-linear terms of a change of the real
and imaginary parts of a right vector. -/
def complexFrameCoefficients (R : Matrix (Fin 2) (Fin 2) ℝ) : ℂ × ℂ :=
  (⟨(R 0 0 + R 1 1)/2,(R 0 1 - R 1 0)/2⟩,⟨(R 0 0 - R 1 1)/2,(R 0 1 + R 1 0)/2⟩)

theorem physicalFrameTable_change (A : ι → E →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (u v : Fin 2 → E) (p q : Fin 2 → W) (R L : Matrix (Fin 2) (Fin 2) ℝ)
    (hr : ∀ i, v i = ∑ k, R k i • u k) (hl : ∀ i, q i = ∑ k, L k i • p k) :
    physicalFrameTable A v q = ((complexFrameCoefficients R).1 • physicalFrameTable A u p +
      (complexFrameCoefficients R).2 • (physicalFrameTable A u p).map conj) * L.map Complex.ofRealHom := by
  ext i k : 1
  apply Complex.ext <;> simp [physicalFrameTable,columnsOfRealImag,complexFrameCoefficients,hr,hl,
    Fin.sum_univ_two,Matrix.mul_apply,Complex.mul_re,Complex.mul_im] <;> ring

/-- Passage from a compatibility chart coordinate to actual real and
imaginary right covectors. This changes no underlying real two-plane. -/
def realRowsOfChart (b : Fin 2 → E) (g : ℂ) : Fin 2 → E :=
  ![(1+g.re) • b 0 + g.im • b 1,g.im • b 0 + (1-g.re) • b 1]

theorem physicalFrameTable_chart (A : ι → E →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b : Fin 2 → E) (Q : Fin 2 → W) (g : ℂ) :
    physicalFrameTable A (realRowsOfChart b g) Q = rightChartColumns (physicalFrameTable A b Q) g := by
  ext i k : 1
  apply Complex.ext <;> simp [physicalFrameTable,columnsOfRealImag,realRowsOfChart,
    rightChartColumns,Complex.mul_re,Complex.mul_im] <;> ring

@[simp] theorem realRowsOfChart_zero (b : Fin 2 → E) : realRowsOfChart b 0 = b := by
  funext i
  fin_cases i <;> simp [realRowsOfChart]

section Curve

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [Fintype ι] [DecidableEq ι]

theorem realRowsOfChart_continuousAt {D : Type*} [TopologicalSpace D] (b : D → Fin 2 → A) (g : D → ℂ)
    (t : D) (hb : ∀ i, ContinuousAt (fun x => b x i) t) (hg : ContinuousAt g t) (i : Fin 2) :
    ContinuousAt (fun x => realRowsOfChart (b x) (g x) i) t := by
  have hre := Complex.continuous_re.continuousAt.comp hg
  have him := Complex.continuous_im.continuousAt.comp hg
  fin_cases i
  · exact ((continuousAt_const.add hre).smul (hb 0)).add (him.smul (hb 1))
  · exact (him.smul (hb 0)).add ((continuousAt_const.sub hre).smul (hb 1))

theorem realRowsOfChart_mem (K : Submodule ℝ A) (b : Fin 2 → A) (g : ℂ) (hb : ∀ i, b i ∈ K)
    (i : Fin 2) : realRowsOfChart b g i ∈ K := by
  fin_cases i <;> exact K.add_mem (K.smul_mem _ (hb 0)) (K.smul_mem _ (hb 1))

/-- For two systems of actual real and imaginary right covectors and left
stress rows on the same two kernel planes, no transition matrices, line
identification or ratio equality are required as input. The two completed
physical graphs have the same ratio derivative at the common center. -/
theorem physical_frame_ratio_germ_of_two_planes
    (position covector : ℝ → ι → A →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (u v : ℝ → Fin 2 → A) (p q : ℝ → Fin 2 → B) (H G : ℝ → Matrix ι ι ℂ) (t₀ : ℝ)
    (hvu : v t₀ = u t₀) (hqp : q t₀ = p t₀)
    (hu₀ : LinearIndependent ℝ (u t₀)) (hp₀ : LinearIndependent ℝ (p t₀))
    (hu : ∀ i, ContinuousAt (fun t => u t i) t₀) (hv : ∀ i, ContinuousAt (fun t => v t i) t₀)
    (hp : ∀ i, ContinuousAt (fun t => p t i) t₀) (hq : ∀ i, ContinuousAt (fun t => q t i) t₀)
    (hker : ∀ᶠ t in 𝓝 t₀, ∃ K : Submodule ℝ A, finrank ℝ K = 2 ∧ (∀ i, u t i ∈ K) ∧ ∀ i, v t i ∈ K)
    (hcoker : ∀ᶠ t in 𝓝 t₀, ∃ L : Submodule ℝ B, finrank ℝ L = 2 ∧ (∀ i, p t i ∈ L) ∧ ∀ i, q t i ∈ L)
    (hphase :
      let X := fun t => physicalFrameTable (position t) (u t) (p t)
      let F := fun t => physicalFrameTable (covector t) (u t) (p t)
      let X' := fun t => physicalFrameTable (position t) (v t) (q t)
      let F' := fun t => physicalFrameTable (covector t) (v t) (q t)
      ∀ᶠ t in 𝓝 t₀, phaseCompatibilityMatrix (X t) (F t) = 0 ∧ (phaseRowGram (X t) (F t) 0 1).im ≠ 0 ∧
        phaseCompatibilityMatrix (X' t) (F' t) = 0 ∧
        (H t).transpose = H t ∧ H t * X t = F t ∧ (phaseImaginaryWeight (H t)).PosDef ∧
        (G t).transpose = G t ∧ G t * X' t = F' t ∧ (phaseImaginaryWeight (G t)).PosDef) :
    let Z := fun t => sqrtWeightedColumns (phaseImaginaryWeight (H t)) (physicalFrameTable (position t) (u t) (p t))
    let Z' := fun t => sqrtWeightedColumns (phaseImaginaryWeight (G t)) (physicalFrameTable (position t) (v t) (q t))
    let R := fun t => spectralRatio (gramCross (Z t)) (gramDet (Z t))
    let R' := fun t => spectralRatio (gramCross (Z' t)) (gramDet (Z' t))
    R' =ᶠ[𝓝 t₀] R ∧ deriv R' t₀ = deriv R t₀ := by
  obtain ⟨M,hM₀,hM,hru⟩ := exists_real_transition_on_two_planes u v t₀ hvu hu₀ hu hv hker
  obtain ⟨L,_,_,hl⟩ := exists_real_transition_on_two_planes p q t₀ hqp hp₀ hp hq hcoker
  have ha : Continuous (fun T : Matrix (Fin 2) (Fin 2) ℝ => (complexFrameCoefficients T).1) := by
    have form : (fun T : Matrix (Fin 2) (Fin 2) ℝ => (complexFrameCoefficients T).1) =
        (fun T => (((T 0 0+T 1 1)/2 : ℝ) : ℂ) +
          (((T 0 1-T 1 0)/2 : ℝ) : ℂ)*Complex.I) := by
      funext T
      apply Complex.ext <;> simp [complexFrameCoefficients]
    rw [form]
    fun_prop
  have ha₀ : (complexFrameCoefficients (M t₀)).1 ≠ 0 := by
    have one : (complexFrameCoefficients (M t₀)).1 = (1 : ℂ) := by
      rw [hM₀]
      apply Complex.ext <;> norm_num [complexFrameCoefficients,Matrix.one_apply]
    rw [one]
    exact one_ne_zero
  have han := (ha.continuousAt.comp hM).eventually_ne ha₀
  apply physical_ratio_deriv_under_compatible_frames _ _ _ _ H G (fun t => (complexFrameCoefficients (M t)).1)
    (fun t => (complexFrameCoefficients (M t)).2) L t₀
  filter_upwards [han,hru,hl,hphase] with t hne hu hl hdata
  exact ⟨hne,hl.1,physicalFrameTable_change (position t) _ _ _ _ _ _ hu.2 hl.2,
    physicalFrameTable_change (covector t) _ _ _ _ _ _ hu.2 hl.2,hdata⟩

end Curve

section Independence

variable [Fintype ι] [DecidableEq ι]
open scoped ComplexOrder

private theorem physicalFrameTable_apply (A : ι → E →ₗ[ℝ] W →ₗ[ℝ] ℝ) (u : Fin 2 → E) (p : Fin 2 → W)
    (i : ι) (k : Fin 2) : physicalFrameTable A u p i k = (A i (u 0) (p k) : ℂ) +
      (A i (u 1) (p k) : ℂ)*Complex.I := (Complex.re_add_im _).symm

/-- Positive physical Gram forces independence of both actual real pairs.
Dependence on the right would make the position and covector entries
of each column a common complex multiple of real entries, giving zero
diagonal Gram. Dependence on the left contradicts the position pivot. -/
theorem real_pairs_independent_of_physical_gram (A B : ι → E →ₗ[ℝ] W →ₗ[ℝ] ℝ) (u : Fin 2 → E) (p : Fin 2 → W)
    (hG : (phaseRowGram (physicalFrameTable A u p) (physicalFrameTable B u p)).PosDef) :
    LinearIndependent ℝ u ∧ LinearIndependent ℝ p := by
  let X := physicalFrameTable A u p
  let F := physicalFrameTable B u p
  have hbad (a : ℂ) (v w : ι → ℝ) (hx : ∀ i, X i 0 = a*(v i:ℂ)) (hf : ∀ i, F i 0 = a*(w i:ℂ)) : False := by
    have hr : ∀ i, star (X i 0) * F i 0 = star (F i 0) * X i 0 := by
      intro i
      rw [hx,hf]
      simp only [Complex.star_def,map_mul,Complex.conj_ofReal]
      ring
    have hzero : phaseRowGram X F 0 0 = 0 := by
      simp only [phaseRowGram,Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
        smul_eq_mul]
      rw [Finset.sum_congr rfl (fun i _ => hr i),sub_self,mul_zero]
    exact (hG.diag_pos (i := 0)).ne' hzero
  have hu : LinearIndependent ℝ u := by
    apply linearIndependent_fin2.mpr
    change u 1 ≠ 0 ∧ ∀ k : ℝ, k • u 1 ≠ u 0
    constructor
    · intro hz
      apply hbad 1 (fun i => A i (u 0) (p 0)) (fun i => B i (u 0) (p 0))
      · intro i; simp [X,physicalFrameTable_apply,hz]
      · intro i; simp [F,physicalFrameTable_apply,hz]
    · intro k hk
      apply hbad ((k:ℂ)+Complex.I) (fun i => A i (u 1) (p 0)) (fun i => B i (u 1) (p 0))
      · intro i; rw [show X i 0 = _ from physicalFrameTable_apply A u p i 0,← hk]; simp <;> ring
      · intro i; rw [show F i 0 = _ from physicalFrameTable_apply B u p i 0,← hk]; simp <;> ring
  let z := fun i => (X.col i,F.col i)
  have hz : (markedPhaseGram z).PosDef := (show markedPhaseGram z = phaseRowGram X F from markedPhaseGram_eq_matrix z).symm ▸ hG
  obtain ⟨V,hV⟩ := exists_marked_position_pivot z hz
  change V * X = 1 at hV
  refine ⟨hu,linearIndependent_fin2.mpr ⟨?_,?_⟩⟩
  · intro e
    have he := congrFun (congrFun hV 1) 1
    have hx (i : ι) : X i 1 = 0 := by simp [X,physicalFrameTable_apply,e]
    simp [Matrix.mul_apply,hx] at he
  · intro k hk
    have hx (i : ι) : X i 0 = (k:ℂ)*X i 1 := by
      simp [X,physicalFrameTable_apply,← hk] <;> ring
    have he : (V*X) 0 0 = (k:ℂ)*(V*X) 0 1 := by
      simp only [Matrix.mul_apply,hx,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp [hV] at he

end Independence

variable {V S N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [Fintype ι] [DecidableEq ι]

/-- The position and covector of the full shape derivative are real
bilinear in the original right covector and left ambient stress. -/
def materialBilinearReadings (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V) (ξ : StrongDual ℝ V) :
    (ι → StrongDual ℝ V →ₗ[ℝ] S →ₗ[ℝ] ℝ) × (ι → StrongDual ℝ V →ₗ[ℝ] S →ₗ[ℝ] ℝ) :=
  let A := contractionKernelCovectorOperator j.toLinearMap
  let X := fun i => (show StrongDual ℝ V →ₗ[ℝ] S →ₗ[ℝ] ℝ from
    { toFun := fun β => (e.coord i).comp (A β).toLinearMap
      map_add' := by intro β γ; ext q; change e.coord i (A (β+γ) q) = _; simp
      map_smul' := by intro k β; ext q; change e.coord i (A (k • β) q) = _; simp })
  let F := fun i => (show StrongDual ℝ V →ₗ[ℝ] S →ₗ[ℝ] ℝ from
    { toFun := fun β => (metricRowCoefficient metric C (mixedStressCovector j ξ β)).toLinearMap.comp (dC (e i)).toLinearMap
      map_add' := by intro β γ; ext q
                     change ξ (A (β+γ) (metricRowRightInverse metric C (dC (e i) q))) = _
                     simp [metricRowCoefficient,mixedStressCovector,A]
      map_smul' := by intro k β; ext q
                      change ξ (A (k • β) (metricRowRightInverse metric C (dC (e i) q))) = _
                      simp [metricRowCoefficient,mixedStressCovector,A] })
  (X,F)

theorem materialBilinearReadings_tables (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V) (ξ : StrongDual ℝ V)
    (r : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S) :
    let T := materialBilinearReadings j metric C dC e ξ
    let U := fun i => fullShapeJetTable j metric e (C,dC) ξ (r i) Q
    physicalFrameTable T.1 r Q = openedRightTable (fun ν => (U ν).1) ∧
      physicalFrameTable T.2 r Q = openedRightTable (fun ν => (U ν).2) := by
  simp only [openedRightTable,physicalRightColumns,Fintype.linearCombination_apply_single,one_smul]
  exact ⟨rfl,rfl⟩

theorem opened_fullShapeJetTable_chart (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V) (ξ : StrongDual ℝ V)
    (r : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S) (g : ℂ) :
    let T := fun (b : Fin 2 → StrongDual ℝ V) i => fullShapeJetTable j metric e (C,dC) ξ (b i) Q
    openedRightTable (fun i => (T (realRowsOfChart r g) i).1) =
      rightChartColumns (openedRightTable (fun i => (T r i).1)) g ∧
    openedRightTable (fun i => (T (realRowsOfChart r g) i).2) =
      rightChartColumns (openedRightTable (fun i => (T r i).2)) g := by
  have h := materialBilinearReadings_tables j metric C dC e ξ r Q
  have h' := materialBilinearReadings_tables j metric C dC e ξ (realRowsOfChart r g) Q
  exact ⟨h'.1.symm.trans ((physicalFrameTable_chart _ _ _ _).trans (congrArg (fun U => rightChartColumns U g) h.1)),
    h'.2.symm.trans ((physicalFrameTable_chart _ _ _ _).trans (congrArg (fun U => rightChartColumns U g) h.2))⟩

/-- The true left stresses live in an actual two-dimensional ambient
submodule at an ordinary node of the square pencil. -/
theorem exists_ordinary_left_stress_plane (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N)
    (hC : Function.Surjective C) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (ξ : StrongDual ℝ V) (h₂ : finrank ℝ (mixedStressPencil j C ξ).ker = 2) :
    ∃ L : Submodule ℝ S, finrank ℝ L = 2 ∧ ∀ q : S,
      q ∈ L ↔ q ∈ C.ker ∧ ∀ β, mixedStressCovector j ξ β q = 0 := by
  let B := mixedStressRieszPencil j C ξ
  let L := B.rangeᗮ.map C.ker.subtype
  have hr : finrank ℝ C.range = finrank ℝ N := by rw [show C.range = ⊤ from LinearMap.range_eq_top.mpr hC,finrank_top]
  have hn := C.toLinearMap.finrank_range_add_finrank_ker
  have hb := B.toLinearMap.finrank_range_add_finrank_ker
  have hK : finrank ℝ B.ker = 2 := by
    change finrank ℝ (mixedStressRieszPencil j C ξ).ker = 2
    rw [mixedStressRieszPencil_ker]
    exact h₂
  have hdual : finrank ℝ (StrongDual ℝ V) = finrank ℝ V := by
    let e : Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V := LinearMap.toContinuousLinearMap
    exact e.symm.finrank_eq.trans Subspace.dual_finrank_eq
  have hmap := (Submodule.equivMapOfInjective C.ker.subtype Subtype.val_injective B.rangeᗮ).finrank_eq
  have ho := B.range.finrank_add_finrank_orthogonal
  refine ⟨L,?_,?_⟩
  · change finrank ℝ C.range + finrank ℝ C.ker = finrank ℝ S at hn
    change finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ (StrongDual ℝ V) at hb
    change finrank ℝ B.rangeᗮ = finrank ℝ L at hmap
    omega
  · intro q
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨w.property,fun β => ?_⟩
      exact (show ⟪B β,w⟫_ℝ = mixedStressCovector j ξ β w from InnerProductSpace.toDual_symm_apply).symm.trans
        ((B.range.mem_orthogonal _).mp hw _ ⟨β,rfl⟩)
    · rintro ⟨hq,hr⟩
      refine ⟨⟨q,hq⟩,(B.range.mem_orthogonal _).mpr ?_,rfl⟩
      rintro _ ⟨β,rfl⟩
      exact (show ⟪B β,(⟨q,hq⟩ : C.ker)⟫_ℝ = mixedStressCovector j ξ β q from InnerProductSpace.toDual_symm_apply).trans (hr β)

/-- Curve and host certificates expressed on the actual full material
position and covector tables. Corank and actual two-sided equations
produce the common right and left planes; the Gram produces both basis
tests. The derivative equality is a conclusion of these data. -/
theorem actual_ordinary_curve_ratio_deriv_eq (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (hC : Function.Surjective C) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (ξ : ℝ → StrongDual ℝ V) (r r' : ℝ → Fin 2 → StrongDual ℝ V) (Q Q' : ℝ → Fin 2 → S)
    (H H' : ℝ → Matrix ι ι ℂ) (t₀ : ℝ) (hr : r' t₀ = r t₀) (hq : Q' t₀ = Q t₀)
    (hc : ∀ i, ContinuousAt (fun t => r t i) t₀ ∧ ContinuousAt (fun t => r' t i) t₀ ∧
      ContinuousAt (fun t => Q t i) t₀ ∧ ContinuousAt (fun t => Q' t i) t₀)
    (hnode : ∀ᶠ t in 𝓝 t₀, finrank ℝ (mixedStressPencil j C (ξ t)).ker = 2 ∧
      (∀ i, mixedStressPencil j C (ξ t) (r t i) = 0 ∧ mixedStressPencil j C (ξ t) (r' t i) = 0) ∧
      (∀ i, Q t i ∈ C.ker ∧ ∀ β, mixedStressCovector j (ξ t) β (Q t i) = 0) ∧
      ∀ i, Q' t i ∈ C.ker ∧ ∀ β, mixedStressCovector j (ξ t) β (Q' t i) = 0)
    (hphase :
      let tab := fun t i => fullShapeJetTable j metric e (C,dC) (ξ t) (r t i) (Q t)
      let tab' := fun t i => fullShapeJetTable j metric e (C,dC) (ξ t) (r' t i) (Q' t)
      let X := fun t => openedRightTable (fun i => (tab t i).1)
      let F := fun t => openedRightTable (fun i => (tab t i).2)
      let X' := fun t => openedRightTable (fun i => (tab' t i).1)
      let F' := fun t => openedRightTable (fun i => (tab' t i).2)
      (phaseRowGram (X t₀) (F t₀)).PosDef ∧
        ∀ᶠ t in 𝓝 t₀, phaseCompatibilityMatrix (X t) (F t) = 0 ∧ (phaseRowGram (X t) (F t) 0 1).im ≠ 0 ∧
          phaseCompatibilityMatrix (X' t) (F' t) = 0 ∧ (H t).transpose = H t ∧ H t*X t = F t ∧
          (phaseImaginaryWeight (H t)).PosDef ∧ (H' t).transpose = H' t ∧ H' t * X' t = F' t ∧
          (phaseImaginaryWeight (H' t)).PosDef) :
    let X := fun t => openedRightTable (fun i => (fullShapeJetTable j metric e (C,dC) (ξ t) (r t i) (Q t)).1)
    let X' := fun t => openedRightTable (fun i => (fullShapeJetTable j metric e (C,dC) (ξ t) (r' t i) (Q' t)).1)
    let Z := fun t => sqrtWeightedColumns (phaseImaginaryWeight (H t)) (X t)
    let Z' := fun t => sqrtWeightedColumns (phaseImaginaryWeight (H' t)) (X' t)
    let R := fun t => spectralRatio (gramCross (Z t)) (gramDet (Z t))
    let R' := fun t => spectralRatio (gramCross (Z' t)) (gramDet (Z' t))
    R' =ᶠ[𝓝 t₀] R ∧ deriv R' t₀ = deriv R t₀ := by
  let A := fun t => (materialBilinearReadings j metric C dC e (ξ t)).1
  let B := fun t => (materialBilinearReadings j metric C dC e (ξ t)).2
  have htab (t) (b : Fin 2 → StrongDual ℝ V) (q : Fin 2 → S) :=
    materialBilinearReadings_tables j metric C dC e (ξ t) b q
  have hX (t) (b : Fin 2 → StrongDual ℝ V) (q : Fin 2 → S) :
      physicalFrameTable (A t) b q = openedRightTable (fun i => (fullShapeJetTable j metric e (C,dC) (ξ t) (b i) q).1) :=
    (htab t b q).1
  have hF (t) (b : Fin 2 → StrongDual ℝ V) (q : Fin 2 → S) :
      physicalFrameTable (B t) b q = openedRightTable (fun i => (fullShapeJetTable j metric e (C,dC) (ξ t) (b i) q).2) :=
    (htab t b q).2
  have hpos : (phaseRowGram (physicalFrameTable (A t₀) (r t₀) (Q t₀))
      (physicalFrameTable (B t₀) (r t₀) (Q t₀))).PosDef := by rw [hX,hF]; exact hphase.1
  have hind := real_pairs_independent_of_physical_gram (A t₀) (B t₀) (r t₀) (Q t₀) hpos
  have hright := hnode.mono fun t hh => (show ∃ K : Submodule ℝ (StrongDual ℝ V), finrank ℝ K = 2 ∧
      (∀ i, r t i ∈ K) ∧ ∀ i, r' t i ∈ K from
    ⟨(mixedStressPencil j C (ξ t)).ker,hh.1,fun i => (hh.2.1 i).1,fun i => (hh.2.1 i).2⟩)
  have hleft : ∀ᶠ t in 𝓝 t₀, ∃ L : Submodule ℝ S, finrank ℝ L = 2 ∧
      (∀ i, Q t i ∈ L) ∧ ∀ i, Q' t i ∈ L := by
    filter_upwards [hnode] with t ht
    obtain ⟨L,hd,hm⟩ := exists_ordinary_left_stress_plane j C hC hdim (ξ t) ht.1
    exact ⟨L,hd,fun i => (hm _).mpr (ht.2.2.1 i),fun i => (hm _).mpr (ht.2.2.2 i)⟩
  have h := physical_frame_ratio_germ_of_two_planes A B r r' Q Q' H H' t₀ hr hq hind.1 hind.2
    (fun i => (hc i).1) (fun i => (hc i).2.1) (fun i => (hc i).2.2.1) (fun i => (hc i).2.2.2)
    hright hleft (by simpa only [hX,hF] using hphase.2)
  simpa only [hX] using h

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_real_transition_on_two_planes
#print axioms CriticalEmbedding.SignedPencils.P04.actual_ordinary_curve_ratio_deriv_eq
