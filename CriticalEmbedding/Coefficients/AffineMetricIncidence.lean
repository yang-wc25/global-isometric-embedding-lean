import CriticalEmbedding.Coefficients.CompactSparseElection
import CriticalEmbedding.Coefficients.SparseGramIncidence
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Affine comparison with a prescribed positive material metric

At a solution of the projected equation the Gram matrix itself gives a
right inverse for the sampled stress. The marks used below are entries on
the sparse graph. The prescribed tensor is a function of the material
point and contributes no marked coordinates.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set MeasureTheory Module Continuation Function
open scoped BigOperators Classical ContDiff Topology

private local instance affineMatrixNorm {I J K : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup K] :
    NormedAddCommGroup (Matrix I J K) := inferInstanceAs (NormedAddCommGroup (I → J → K))

private local instance affineMatrixSpace {I J K 𝕜 : Type*} [Fintype I] [Fintype J] [NormedField 𝕜]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K] : NormedSpace 𝕜 (Matrix I J K) :=
  inferInstanceAs (NormedSpace 𝕜 (I → J → K))

section JointFrame

variable {n k v q : ℕ} {O U A L B R J : Type*} [Fintype O] [Fintype U] [Fintype A]
  [Fintype L] [Fintype B] [Fintype R] [Fintype J]

private def realEntries (k v : ℕ) : Matrix (Fin k) (Fin v) ℂ →L[ℝ] Matrix (Fin k) (Fin v) ℝ := by
  change (Fin k → Fin v → ℂ) →L[ℝ] (Fin k → Fin v → ℝ)
  exact ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    Complex.reCLM.comp ((ContinuousLinearMap.proj j : (Fin v → ℂ) →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj i : (Fin k → Fin v → ℂ) →L[ℝ] (Fin v → ℂ)))

private def complexEntries (k v : ℕ) : Matrix (Fin k) (Fin v) ℝ →L[ℝ] Matrix (Fin k) (Fin v) ℂ := by
  change (Fin k → Fin v → ℝ) →L[ℝ] (Fin k → Fin v → ℂ)
  exact ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    Complex.ofRealCLM.comp ((ContinuousLinearMap.proj j : (Fin v → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : (Fin k → Fin v → ℝ) →L[ℝ] (Fin v → ℝ)))

private def projectedFrameCLM (ord : Fin v ≃ RegisteredNames O A B J) :
    (RegisteredNames O A B J → Fin k → ℂ) →L[ℂ] Matrix (Fin k) (Fin v) ℂ := by
  change (RegisteredNames O A B J → Fin k → ℂ) →L[ℂ] (Fin k → Fin v → ℂ)
  exact ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj i : (Fin k → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj (ord j) : (RegisteredNames O A B J → Fin k → ℂ) →L[ℂ] (Fin k → ℂ))

private theorem projectedFrameCLM_onto (ord : Fin v ≃ RegisteredNames O A B J) :
    Surjective (projectedFrameCLM (k := k) ord) := by
  intro y
  refine ⟨fun j i => y i (ord.symm j), ?_⟩
  ext i j
  change y i (ord.symm (ord j))=y i j
  rw [ord.symm_apply_apply]

private def complexJointFrame (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) (T : Matrix (Fin k) (Fin n) ℂ) (t : Fin q → ℂ) :
    Matrix (Fin k) (Fin v) ℂ := T * jointFullMaterial idx ord t

private theorem smooth_complexJointFrame (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) (T : Matrix (Fin k) (Fin n) ℂ) :
    ContDiff ℂ ∞ (complexJointFrame idx ord T) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℂ ∞ (fun t => ∑ b, T i b * jointFullMaterial idx ord t b j)
  exact ContDiff.sum fun b _ => contDiff_const.mul
    ((contDiff_apply ℂ (fun _ : Fin v => ℂ) j).comp
      ((contDiff_apply ℂ (fun _ : Fin n => Fin v → ℂ) b).comp (contDiff_jointFullMaterial idx ord)))

private theorem complexJointFrame_onto (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) (T : Matrix (Fin k) (Fin n) ℂ) (t : Fin q → ℂ)
    (ho : (T*frozenOldBasic (frozenPart idx t)).rank = k)
    (hl : (T*frozenLeftBasic (frozenPart idx t)).rank = k)
    (hr : (T*frozenRightBasic (frozenPart idx t)).rank = k) :
    Surjective (fderiv ℂ (complexJointFrame idx ord T) t) := by
  let x := frozenPart idx t
  let w := operativePart idx t
  let X := projectedJointRegisterValues (A := A) (B := B) (J := J) T (frozenOldBasic x)
    (frozenLeftBasic x) (frozenRightBasic x) (frozenOldLeft x) (frozenOldRight x)
  let F := complexJointFrame idx ord T
  let L₀ := projectedFrameCLM (k := k) ord
  have hX : DifferentiableAt ℂ X w := by
    let C₀ := projectedJointRegisterRead (O := O) (A := A) (B := B) (J := J)
      T (frozenOldBasic x) (frozenLeftBasic x) (frozenRightBasic x)
    change DifferentiableAt ℂ (fun u => _ + C₀ u) w
    exact (differentiableAt_const _).add C₀.differentiableAt
  have hXF : F ∘ freezeJoint idx t = L₀ ∘ X := by
    funext u
    exact jointFullMaterial_freeze_projection idx ord T t u
  have h₁ := fderiv_comp (𝕜 := ℂ) w
    ((smooth_complexJointFrame idx ord T).differentiable (by simp) _)
    ((contDiff_freezeJoint idx t).differentiable (by simp) w)
  change fderiv ℂ (F ∘ freezeJoint idx t) w = _ at h₁
  rw [hXF, (L₀.hasFDerivAt.comp w hX.hasFDerivAt).fderiv, freezeJoint_self] at h₁
  have honto := (projectedFrameCLM_onto (k := k) ord).comp
    (projectedJointRegisterValues_submersive T (frozenOldBasic x) (frozenLeftBasic x)
      (frozenRightBasic x) (frozenOldLeft x) (frozenOldRight x) w ho hl hr)
  intro y
  obtain ⟨z,hz⟩ := honto y
  exact ⟨fderiv ℂ (freezeJoint idx t) w z,(DFunLike.congr_fun h₁ z).symm.trans hz⟩

def realJointFrame (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) (T : Matrix (Fin k) (Fin n) ℝ) (t : Fin q → ℝ) :
    Matrix (Fin k) (Fin v) ℝ :=
  realEntries k v (complexJointFrame idx ord (T.map (algebraMap ℝ ℂ)) (realCoefficientSlice q t))

theorem smooth_realJointFrame (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) (T : Matrix (Fin k) (Fin n) ℝ) :
    ContDiff ℝ ∞ (realJointFrame idx ord T) :=
  (realEntries k v).contDiff.comp
    (((smooth_complexJointFrame idx ord (T.map (algebraMap ℝ ℂ))).restrict_scalars ℝ).comp
      (realCoefficientSlice q).contDiff)

theorem realJointFrame_physical (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) (T : Matrix (Fin k) (Fin n) ℝ)
    (w : JointNumberSpace O U A L B R) (α : RegisteredInputs L R U J → Fin n → ℝ) :
    realJointFrame idx ord T (assemblePhysicalJet idx (w,α)) = T*realSparseMaterialColumns ord w α := by
  unfold realJointFrame complexJointFrame
  rw [jointFullMaterial_eq_actualSparseColumns, ← realSparseMaterialColumns_map, ← Matrix.map_mul]
  ext i j
  exact Complex.ofReal_re _

private theorem realJointFrame_cast (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) (T : Matrix (Fin k) (Fin n) ℝ) (t : Fin q → ℝ) :
    complexEntries k v (realJointFrame idx ord T t) =
      complexJointFrame idx ord (T.map (algebraMap ℝ ℂ)) (realCoefficientSlice q t) := by
  obtain ⟨⟨w,α⟩,rfl⟩ := assemblePhysicalJet_onto idx t
  rw [realJointFrame_physical]
  change (T*realSparseMaterialColumns ord w α).map (algebraMap ℝ ℂ) =
    T.map (algebraMap ℝ ℂ) * jointFullMaterial idx ord _
  rw [jointFullMaterial_eq_actualSparseColumns, ← realSparseMaterialColumns_map]
  exact Matrix.map_mul

/-- On a real grid chart the full complex frame derivative descends to
the full real frame derivative, since the entire real slice takes values
in real matrices. -/
theorem realJointFrame_onto (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) (T : Matrix (Fin k) (Fin n) ℝ) (t : Fin q → ℝ)
    (ho : (T.map (algebraMap ℝ ℂ)*frozenOldBasic (frozenPart idx (realCoefficientSlice q t))).rank = k)
    (hl : (T.map (algebraMap ℝ ℂ)*frozenLeftBasic (frozenPart idx (realCoefficientSlice q t))).rank = k)
    (hr : (T.map (algebraMap ℝ ℂ)*frozenRightBasic (frozenPart idx (realCoefficientSlice q t))).rank = k) :
    Surjective (fderiv ℝ (realJointFrame idx ord T) t) := by
  let F := complexJointFrame idx ord (T.map (algebraMap ℝ ℂ))
  let G := realJointFrame idx ord T
  let D := fderiv ℝ G t
  let C₀ := complexEntries k v
  have honto := complexJointFrame_onto idx ord (T.map (algebraMap ℝ ℂ)) (realCoefficientSlice q t) ho hl hr
  have hnorm := holomorphicNormal_realRaw_rank (id : (Fin q → ℝ) → Fin q → ℝ) t differentiableAt_id
    (by rw [fderiv_id]; exact Function.surjective_id) F
    ((smooth_complexJointFrame idx ord _).differentiable (by simp) _)
  have he : (fun z => F (realCoefficientSlice q (id z))) = C₀ ∘ G :=
    funext fun z => (realJointFrame_cast idx ord T z).symm
  have hD := ((smooth_realJointFrame idx ord T).differentiable (by simp) t).hasFDerivAt
  have htop : LinearMap.range (fderiv ℂ F (realCoefficientSlice q (id t))).toLinearMap=⊤ :=
    LinearMap.range_eq_top.mpr honto
  have hCD : fderiv ℝ (C₀ ∘ G) t=C₀.comp D := (C₀.hasFDerivAt.comp t hD).fderiv
  rw [htop,finrank_top,he,hCD] at hnorm
  have hrange : LinearMap.range (C₀.comp D).toLinearMap = (LinearMap.range D.toLinearMap).map C₀.toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨u,rfl⟩
      exact ⟨D u,⟨u,rfl⟩,rfl⟩
    · rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨u,rfl⟩
  rw [hrange] at hnorm
  have hsame : Module.finrank ℂ (Matrix (Fin k) (Fin v) ℂ) = Module.finrank ℝ (Matrix (Fin k) (Fin v) ℝ) := by
    simp only [Module.finrank_matrix,Module.finrank_self,Fintype.card_fin]
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [← hsame]
  exact hnorm.trans (Submodule.finrank_map_le _ _)

end JointFrame

section StressAndMetric

variable {k v a : ℕ}

/-- A full-row-rank real restriction preserves positive definiteness. -/
theorem restrictedMetric_posDef (g : Matrix (Fin a) (Fin a) ℝ) (hg : g.PosDef)
    (T : Matrix (Fin k) (Fin a) ℝ) (hT : T.rank = k) : (T*g*T.transpose).PosDef := by
  obtain ⟨R,hR⟩ := fillRegister T (by simpa using hT) (1 : Matrix (Fin k) (Fin k) ℝ)
  have hi : Injective T.vecMul := by
    intro u w hu
    have hh := congrArg R.vecMul hu
    simpa only [Matrix.vecMul_vecMul,hR,Matrix.vecMul_one] using hh
  have hh := hg.mul_mul_conjTranspose_same (B := T) hi
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hh

/-- The original Gram equality forces the full row rank of YD and
supplies an explicit right inverse even when D itself is singular. -/
theorem affineGram_rightInverse (Y : Matrix (Fin k) (Fin v) ℝ) (D : Matrix (Fin v) (Fin v) ℝ)
    (g : Matrix (Fin k) (Fin k) ℝ) (hg : g.PosDef) (h : Y*D*Y.transpose = -g) :
    Y*D*(Y.transpose*(Y*D*Y.transpose)⁻¹) = 1 := by
  have hu : IsUnit (Y*D*Y.transpose).det := by
    rw [h, Matrix.det_neg]
    exact (isUnit_neg_one.pow _).mul (isUnit_iff_ne_zero.mpr hg.det_pos.ne')
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu]

theorem affineGram_stressRank (Y : Matrix (Fin k) (Fin v) ℝ) (D : Matrix (Fin v) (Fin v) ℝ)
    (g : Matrix (Fin k) (Fin k) ℝ) (hg : g.PosDef) (h : Y*D*Y.transpose = -g) :
    k ≤ D.rank := by
  have hR := affineGram_rightInverse Y D g hg h
  let R := Y.transpose*(Y*D*Y.transpose)⁻¹
  have hr := Matrix.rank_mul_le_left (Y*D) R
  change (Y*D*R).rank ≤ (Y*D).rank at hr
  rw [show Y*D*R = 1 from hR,Matrix.rank_one,Fintype.card_fin] at hr
  exact hr.trans (Matrix.rank_mul_le_right Y D)

theorem affineGramDerivative_onto (Y : Matrix (Fin k) (Fin v) ℝ) (D : Matrix (Fin v) (Fin v) ℝ)
    (hs : D.IsSymm) (g : Matrix (Fin k) (Fin k) ℝ) (hg : g.PosDef) (h : Y*D*Y.transpose = -g) :
    Surjective (fderiv ℝ (frameGram (finiteCoordinateStress D) (finiteCoordinateStress_symm D hs)) Y) :=
  frameGram_surjective_of_matrix_inverse D hs Y _ (affineGram_rightInverse Y D g hg h)

abbrev AffineGraphSlot (s : Fin v → Finset (Fin v)) := (i : Fin v) × ↥(s i)

private def graphEntry (s : Fin v → Finset (Fin v)) (u : AffineGraphSlot s → ℝ) (i j : Fin v) : ℝ :=
  if h : j ∈ s i then u ⟨i,⟨j,h⟩⟩ else 0

def affineGraphWitness (s : Fin v → Finset (Fin v)) (u : AffineGraphSlot s → ℝ) :
    Matrix (Fin v) (Fin v) ℝ := fun i j => (graphEntry s u i j + graphEntry s u j i)/2

theorem affineGraphWitness_symm (s : Fin v → Finset (Fin v)) (u : AffineGraphSlot s → ℝ) :
    (affineGraphWitness s u).IsSymm := by
  ext i j
  change (graphEntry s u j i + graphEntry s u i j)/2 = (graphEntry s u i j + graphEntry s u j i)/2
  rw [add_comm (graphEntry s u j i)]

theorem affineGraphWitness_covers (s : Fin v → Finset (Fin v)) (D : Matrix (Fin v) (Fin v) ℝ)
    (hs : D.IsSymm) (hD : ∀ i j, j ∉ s i → D i j = 0) :
    ∃ u, affineGraphWitness s u = D := by
  let u : AffineGraphSlot s → ℝ := fun ij => D ij.1 ij.2.val
  have he (i j : Fin v) : graphEntry s u i j = D i j := by
    by_cases hj : j ∈ s i
    · simp [graphEntry,u,hj]
    · simp [graphEntry,hj,hD i j hj]
  refine ⟨u,?_⟩
  ext i j
  change (graphEntry s u i j + graphEntry s u j i)/2 = _
  rw [he,he,hs.apply j i]
  ring

theorem smooth_affineGraphWitness (s : Fin v → Finset (Fin v)) : ContDiff ℝ ∞ (affineGraphWitness s) := by
  have he (i j : Fin v) : ContDiff ℝ ∞ (fun u : AffineGraphSlot s → ℝ => graphEntry s u i j) := by
    by_cases h : j ∈ s i
    · simpa only [graphEntry,dif_pos h] using contDiff_apply ℝ (fun _ : AffineGraphSlot s => ℝ) ⟨i,⟨j,h⟩⟩
    · simp only [graphEntry,dif_neg h]
      exact contDiff_const
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ((he i j).add (he j i)).div_const 2

theorem affineGraphWitness_finrank (s : Fin v → Finset (Fin v)) :
    Module.finrank ℝ (AffineGraphSlot s → ℝ) = ∑ i : Fin v, (s i).card := by
  simp [AffineGraphSlot,Module.finrank_pi,Fintype.card_sigma]

private theorem gram_entry (Y : Matrix (Fin k) (Fin v) ℝ) (D : Matrix (Fin v) (Fin v) ℝ)
    (h : D.IsSymm) (i j : Fin k) :
    frameGram (finiteCoordinateStress D) (finiteCoordinateStress_symm D h) Y (Sym2.mk i j) =
      (Y*D*Y.transpose) i j :=
  finiteCoordinateStress_pairing D Y Y.transpose i j

end StressAndMetric

section MarkedProjection

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {p k v : ℕ}

/-- A smooth symmetric form may depend on any finite-dimensional mark.
Only the dimension of this parameter appears in the affine fee, even if
the resulting matrix has many more independent-looking entries. -/
theorem markedAffineMetric_projection_null {Mark : Type*} [NormedAddCommGroup Mark] [NormedSpace ℝ Mark]
    [FiniteDimensional ℝ Mark] (W : Mark → Matrix (Fin v) (Fin v) ℝ) (Dsym : ∀ u, (W u).IsSymm)
    (hsW : ContDiff ℝ ∞ W)
    (V : Set X) (hV : IsOpen V) (g : X → Matrix (Fin k) (Fin k) ℝ)
    (hgs : ∀ x, (g x).IsSymm) (hg : ContDiffOn ℝ ∞ g V)
    (Y : (Fin p → ℝ) × X → Matrix (Fin k) (Fin v) ℝ) (hY : ContDiffOn ℝ ∞ Y (univ ×ˢ V))
    (hfee : Module.finrank ℝ X + Module.finrank ℝ Mark < (k+1).choose 2) :
    volume (Prod.fst '' {z ∈ univ ×ˢ V | (g z.2).PosDef ∧
      Surjective (fderiv ℝ (fun t => Y (t,z.2)) z.1) ∧
      ∃ u : Mark, Y z*W u*(Y z).transpose = -(g z.2)}) = 0 := by
  let Z := (Fin p → ℝ) × (X × Mark)
  let π := fun z : Z => (z.1,z.2.1)
  let Ω := π ⁻¹' (univ ×ˢ V)
  let N (u : Mark) (y : Fin k → Fin v → ℝ) :=
    frameGram (finiteCoordinateStress (W u)) (finiteCoordinateStress_symm _ (Dsym u)) y
  let G := fun z : Z => N z.2.2 (Y (π z)) + symmetricEntries (g z.2.1) (hgs z.2.1)
  let bad := {z : Z | π z ∈ univ ×ˢ V ∧ (g z.2.1).PosDef ∧
    Surjective (fderiv ℝ (fun t => Y (t,z.2.1)) z.1) ∧
    Y (π z)*W z.2.2*(Y (π z)).transpose = -(g z.2.1)}
  have hπ : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hΩ : IsOpen Ω := (isOpen_univ.prod hV).preimage hπ.continuous
  have hY' : ContDiffOn ℝ ∞ (Y ∘ π) Ω := hY.comp hπ.contDiffOn (fun _ h => h)
  have hW : ContDiff ℝ ∞ (fun z : Z => W z.2.2) :=
    hsW.comp (contDiff_snd.comp contDiff_snd)
  have hg' : ContDiffOn ℝ ∞ (fun z : Z => g z.2.1) Ω :=
    hg.comp (contDiff_fst.comp contDiff_snd).contDiffOn (fun _ h => h.2)
  have hsmooth : ContDiffOn ℝ ∞ G Ω := by
    apply contDiffOn_pi.mpr
    intro q
    refine Sym2.ind ?_ q
    intro i j
    change ContDiffOn ℝ ∞ (fun z : Z =>
      finiteCoordinateStress (W z.2.2) (Y (π z) i) (Y (π z) j) + g z.2.1 i j) Ω
    apply ContDiffOn.add _ (contDiffOn_pi.mp (contDiffOn_pi.mp hg' i) j)
    simp only [finiteCoordinateStress_apply]
    apply ContDiffOn.sum
    intro b _
    apply ContDiffOn.sum
    intro c _
    exact (contDiffOn_pi.mp (contDiffOn_pi.mp hW.contDiffOn b) c).mul
      ((contDiffOn_pi.mp (contDiffOn_pi.mp hY' i) b).mul (contDiffOn_pi.mp (contDiffOn_pi.mp hY' j) c))
  have hzero (z : Z) (hz : z ∈ bad) : G z = 0 := by
    funext q
    refine Sym2.ind ?_ q
    intro i j
    change frameGram _ _ (Y (π z)) (Sym2.mk i j) + g z.2.1 i j = 0
    rw [gram_entry (Y (π z)) (W z.2.2) (Dsym z.2.2) i j,hz.2.2.2]
    exact neg_add_cancel _
  have hnull : volume (Prod.fst '' bad) = 0 := by
    apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume bad Prod.fst
    intro z hz
    have hΩz : z ∈ Ω := hz.1
    have hfull := (hsmooth.contDiffAt (hΩ.mem_nhds hΩz)).differentiableAt (by simp)
    have hslice := hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2
    have hYd := (hY.contDiffAt ((isOpen_univ.prod hV).mem_nhds hz.1)).differentiableAt (by simp)
    have hyr := hYd.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2.1).differentiableAt
    have hn := ((contDiff_frameGram (finiteCoordinateStress (W z.2.2))
      (finiteCoordinateStress_symm _ (Dsym z.2.2))).differentiable (by simp) (Y (π z))).hasFDerivAt
    have hder := (hn.comp z.1 hyr.hasFDerivAt).add_const (symmetricEntries (g z.2.1) (hgs z.2.1))
    have hsame : fderiv ℝ (fun t => G (t,z.2)) z.1 =
        (fderiv ℝ (N z.2.2) (Y (π z))).comp (fderiv ℝ (fun t => Y (t,z.2.1)) z.1) :=
      hder.fderiv
    have hsur : Surjective (fderiv ℝ G z) := by
      intro S
      have hcomp := (affineGramDerivative_onto (Y (π z)) (W z.2.2) (Dsym _) _ hz.2.1 hz.2.2.2).comp hz.2.2.1
      obtain ⟨u,hu⟩ := hcomp S
      have hchain := (hfull.hasFDerivAt.comp z.1 hslice).fderiv
      change fderiv ℝ (fun t => G (t,z.2)) z.1 = _ at hchain
      rw [hsame] at hchain
      exact ⟨(u,0),(DFunLike.congr_fun hchain u).symm.trans hu⟩
    have hdim : Module.finrank ℝ Z < p+Module.finrank ℝ (LinearMap.range (fderiv ℝ G z).toLinearMap) := by
      rw [LinearMap.range_eq_top.mpr hsur,finrank_top,symmetricPivotCoordinates_finrank]
      change Module.finrank ℝ ((Fin p → ℝ) × (X × Mark)) < _
      rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_fin_fun]
      omega
    obtain ⟨T,hT,hzT,_,hTnull⟩ := GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
      hΩ hsmooth contDiff_fst.contDiffOn hΩz (hzero z hz) hdim
    refine ⟨T,hT,hzT,measure_mono_null ?_ hTnull⟩
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,⟨hy.2,hzero y hy.1⟩,rfl⟩
  apply measure_mono_null _ hnull
  rintro _ ⟨z,⟨h,hg₀,ho,u,hzero⟩,rfl⟩
  exact ⟨(z.1,z.2,u),⟨h,hg₀,ho,hzero⟩,rfl⟩

/-- The mark is an unrestricted real graph-weight vector. The actual
Gram equation supplies its entire normal on the material frame slice. -/
theorem affineMetricChart_projection_null (s : Fin v → Finset (Fin v))
    (V : Set X) (hV : IsOpen V) (g : X → Matrix (Fin k) (Fin k) ℝ)
    (hgs : ∀ x, (g x).IsSymm) (hg : ContDiffOn ℝ ∞ g V)
    (Y : (Fin p → ℝ) × X → Matrix (Fin k) (Fin v) ℝ) (hY : ContDiffOn ℝ ∞ Y (univ ×ˢ V))
    (hfee : Module.finrank ℝ X + (∑ i : Fin v, (s i).card) < (k+1).choose 2) :
    volume (Prod.fst '' {z ∈ univ ×ˢ V | (g z.2).PosDef ∧
      Surjective (fderiv ℝ (fun t => Y (t,z.2)) z.1) ∧
      ∃ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm ∧ (∀ i j, j ∉ s i → D i j = 0) ∧
        Y z*D*(Y z).transpose = -(g z.2)}) = 0 := by
  have hnull := markedAffineMetric_projection_null (affineGraphWitness s) (affineGraphWitness_symm s)
    (smooth_affineGraphWitness s) V hV g hgs hg Y hY (by rwa [affineGraphWitness_finrank])
  apply measure_mono_null _ hnull
  rintro _ ⟨z,⟨h,hg₀,ho,D,hD,hsupp,hzero⟩,rfl⟩
  obtain ⟨u,hu⟩ := affineGraphWitness_covers s D hD hsupp
  exact ⟨z,⟨h,hg₀,ho,u,by simpa only [hu] using hzero⟩,rfl⟩

end MarkedProjection

/-- The real affine fee dominates the entire graph, uniformly in its
number of vertices and formal rank. The cutoff is shared with the
large-rank homogeneous comparison. -/
theorem absoluteAffineMetricBill (C n : ℕ) (hn : (largeProjectedSparseRealBill C).choose ≤ n) :
    n+n/20+C*(Nat.sqrt n+1)+C*n*(Nat.sqrt n+1) < (commonProjectionWidth n+1).choose 2 := by
  let k := commonProjectionWidth n
  let w := C*n*(Nat.sqrt n+1)
  let r := w+k+10001
  have hr : 10000 < r := by dsimp [r]; omega
  have h := (largeProjectedSparseRealBill C).choose_spec n hn r hr 0 (Nat.zero_le _) (by simp)
    0 (Nat.zero_le _) w (by dsimp [r]; omega) le_rfl
  have hb := h.2 (show k < r by dsimp [r]; omega)
  have hh : 2*(k/2) ≤ k := by omega
  have hP := Nat.mul_le_mul (show k-k/2 ≤ k+1 by omega) hh
  have hfee : (k-k/2)*(k/2) ≤ (k+1).choose 2 := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel]
    have he : (k-k/2)*(2*(k/2)) = 2*((k-k/2)*(k/2)) := by ring
    rw [he] at hP
    omega
  change n+n/20+C*(Nat.sqrt n+1)+4*n+2*w < (k-k/2)*(k/2) at hb
  change n+n/20+C*(Nat.sqrt n+1)+w < (k+1).choose 2
  omega

section JointProjection

variable {X O U A L B R J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [Fintype O] [Fintype U] [Fintype A] [Fintype L] [Fintype B] [Fintype R]
  [Fintype J] {n k a q v p : ℕ}

def realAffineGrid (Q : commonGrid n a) : Matrix (Fin (commonProjectionWidth n)) (Fin a) ℝ :=
  fun i j => ((Q i j).val : ℝ)

private theorem rank_cast_le_original {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) :
    (M.map (algebraMap ℝ ℂ)).rank ≤ M.rank := by
  let φ := algebraMap ℝ ℂ
  obtain ⟨i,j,hp⟩ := existsRectangularMinorOfLE (M.map φ) le_rfl
  have hm : (M.submatrix i j).det ≠ 0 := by
    intro h
    apply hp
    have det : ((M.map φ).submatrix i j).det = φ (M.submatrix i j).det := (φ.map_det (M.submatrix i j)).symm
    rw [det,h,map_zero]
  have hr := Matrix.rank_of_det_ne_zero hm
  rw [Fintype.card_fin] at hr
  exact hr.symm.le.trans (M.rank_submatrix_le i j)

theorem contDiffOn_metricCongruence (V : Set X) (g : X → Matrix (Fin a) (Fin a) ℝ)
    (hg : ContDiffOn ℝ ∞ g V) (T : Matrix (Fin k) (Fin a) ℝ) :
    ContDiffOn ℝ ∞ (fun x => T*g x*T.transpose) V := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  change ContDiffOn ℝ ∞ (fun x => ∑ b, (∑ c, T i c*g x c b)*T j b) V
  exact ContDiffOn.sum fun b _ => (ContDiffOn.sum fun c _ =>
    contDiffOn_const.mul (contDiffOn_pi.mp (contDiffOn_pi.mp hg c) b)).mul contDiffOn_const

theorem jointAffineGridAtRegular (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) (o : Fin (selectedRegisterWidth n) ↪ U)
    (l : Fin (selectedRegisterWidth n) ↪ L) (r : Fin (selectedRegisterWidth n) ↪ R)
    (H : Matrix (Fin a) (Fin n) ℝ) (hH : H.rank = a) (ha : n-2 ≤ a) (hn : 600 ≤ n)
    (t : Fin q → ℝ) (hreg : regularBasicRegisters idx o l r t) :
    ∃ Q : commonGrid n a, (realAffineGrid Q).rank = commonProjectionWidth n ∧
      Surjective (fderiv ℝ (realJointFrame idx ord (realAffineGrid Q*H)) t) := by
  let f := frozenPart idx t
  let φ := algebraMap ℝ ℂ
  have hHc : (H.map φ).rank = a :=
    (complexifyFullRowRank H (hH.trans (Fintype.card_fin _).symm)).trans (Fintype.card_fin _)
  have hℓ : 6 ≤ selectedRegisterWidth n := by dsimp [selectedRegisterWidth]; omega
  obtain ⟨Q,ho,hl,hr⟩ := threeRegisters_projectedRanks (frozenOldBasic f) (frozenLeftBasic f) (frozenRightBasic f)
    o l r hreg.1 hreg.2.1 hreg.2.2 (H.map φ) hHc ha hℓ
  let G := realAffineGrid (n := n) Q
  have hcast : G.map φ = complexGrid Q := by
    ext i j
    change (((Q i j).val : ℝ) : ℂ) = ((Q i j).val : ℂ)
    norm_cast
  have hh : (G*H).map φ = complexGrid Q*H.map φ := by rw [Matrix.map_mul,hcast]
  have h₁ : (complexGrid Q).rank ≥ commonProjectionWidth n := by
    exact ho.symm.le.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _))
  have hG : G.rank = commonProjectionWidth n := le_antisymm (by simpa using G.rank_le_card_height)
    (by have hh₁ := rank_cast_le_original G; rw [hcast] at hh₁; exact h₁.trans hh₁)
  refine ⟨Q,hG,?_⟩
  apply realJointFrame_onto
  all_goals rw [hh]
  · exact ho
  · exact hl
  · exact hr

private theorem realJointFrame_mul (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) (G : Matrix (Fin k) (Fin a) ℝ)
    (H : Matrix (Fin a) (Fin n) ℝ) (t : Fin q → ℝ) :
    realJointFrame idx ord (G*H) t = G*realJointFrame idx ord H t := by
  obtain ⟨⟨w,α⟩,rfl⟩ := assemblePhysicalJet_onto idx t
  rw [realJointFrame_physical,realJointFrame_physical,Matrix.mul_assoc]

/-- On any prescribed real plane of codimension at most two, exclude
the affine equation for all real sparse symmetric witnesses of every
rank. The only raw differential input is the elementary joint reader. -/
theorem jointAffineMetric_projection_null (C : ℕ)
    (hn : max 600 (max (inertiaSquareRootReserve C).choose (largeProjectedSparseRealBill C).choose) ≤ n)
    (idx : FullJointCells O U A L B R J n ≃ Fin q) (ord : Fin v ≃ RegisteredNames O A B J)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (r : Fin (selectedRegisterWidth n) ↪ R) (H : Matrix (Fin a) (Fin n) ℝ) (hH : H.rank = a) (ha : n-2 ≤ a)
    (s : Fin v → Finset (Fin v)) (htotal : (∑ i : Fin v, (s i).card) ≤ C*n*(Nat.sqrt n+1))
    (V : Set X) (hV : IsOpen V) (g : X → Matrix (Fin a) (Fin a) ℝ)
    (hgs : ∀ x, (g x).IsSymm) (hg : ContDiffOn ℝ ∞ g V) (hpos : ∀ x ∈ V, (g x).PosDef)
    (raw : (Fin p → ℝ) × X → Fin q → ℝ) (hs : ContDiffOn ℝ ∞ raw (univ ×ˢ V))
    (hsub : ∀ t x, x ∈ V → Surjective (fderiv ℝ (fun u => raw (u,x)) t))
    (hX : Module.finrank ℝ X ≤ n+n/20+C*(Nat.sqrt n+1)) :
    let Y := fun z => realJointFrame idx ord H (raw z)
    volume (Prod.fst '' {z ∈ univ ×ˢ V | ∃ D : Matrix (Fin v) (Fin v) ℝ,
      D.IsSymm ∧ (∀ i j, j ∉ s i → D i j = 0) ∧ Y z*D*(Y z).transpose = -(g z.2)}) = 0 := by
  let k := commonProjectionWidth n
  let B := fun z => realJointFrame idx ord H (raw z)
  let Y := fun (Q : commonGrid n a) z => realJointFrame idx ord (realAffineGrid Q*H) (raw z)
  let gQ := fun (Q : commonGrid n a) x => realAffineGrid Q*g x*(realAffineGrid Q).transpose
  let S := fun Q : commonGrid n a => {z ∈ univ ×ˢ V | (gQ Q z.2).PosDef ∧
    Surjective (fderiv ℝ (fun t => Y Q (t,z.2)) z.1) ∧ ∃ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm ∧
      (∀ i j, j ∉ s i → D i j = 0) ∧ Y Q z*D*(Y Q z).transpose = -(gQ Q z.2)}
  have h₀ := (le_max_left _ _).trans hn
  have h₁ := (le_max_right _ _).trans hn
  have htail := (inertiaSquareRootReserve C).choose_spec n ((le_max_left _ _).trans h₁) (C*(Nat.sqrt n+1)) le_rfl
  have hbasicfee : Module.finrank ℝ X < (n-(selectedRegisterWidth n-2))*2 := by
    dsimp [selectedRegisterWidth]
    omega
  have hbasic := jointBasicRegisterFailure_projection_null idx o l r
    (by dsimp [selectedRegisterWidth]; omega) V hV raw hs hsub hbasicfee
  have hcost := (Nat.add_le_add hX htotal).trans_lt (absoluteAffineMetricBill C n ((le_max_right _ _).trans h₁))
  have hnul (Q : commonGrid n a) : volume (Prod.fst '' S Q) = 0 := by
    let T := realAffineGrid Q
    have hsym (x : X) : (gQ Q x).IsSymm := by
      change (T*g x*T.transpose).transpose = T*g x*T.transpose
      have h := hgs x
      change (g x).transpose = g x at h
      simp only [Matrix.transpose_mul,Matrix.transpose_transpose,h,Matrix.mul_assoc]
    have hsm : ContDiffOn ℝ ∞ (gQ Q) V := contDiffOn_metricCongruence V g hg T
    exact affineMetricChart_projection_null s V hV (gQ Q) hsym hsm (Y Q)
      ((smooth_realJointFrame idx ord _).comp_contDiffOn hs) hcost
  apply measure_mono_null _ (measure_union_null hbasic (measure_iUnion_null hnul))
  rintro _ ⟨z,⟨hz,D,hD,hsupp,hzero⟩,rfl⟩
  by_cases hreg : regularBasicRegisters idx o l r (raw z)
  · obtain ⟨Q,hQ,honto⟩ := jointAffineGridAtRegular idx ord o l r H hH ha h₀ (raw z) hreg
    let T := realAffineGrid Q
    have hd := (hs.contDiffAt ((isOpen_univ.prod hV).mem_nhds hz)).differentiableAt (by simp)
    have hrd := hd.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2).differentiableAt
    have hchain := (((smooth_realJointFrame idx ord (T*H)).differentiable (by simp) (raw z)).hasFDerivAt.comp z.1
      hrd.hasFDerivAt).fderiv
    have hh : Surjective (fderiv ℝ (fun t => Y Q (t,z.2)) z.1) := by
      rw [show fderiv ℝ (fun t => Y Q (t,z.2)) z.1 = _ from hchain]
      exact honto.comp (hsub z.1 z.2 hz.2)
    refine Or.inr (mem_iUnion.mpr ⟨Q,z,⟨hz,restrictedMetric_posDef _ (hpos z.2 hz.2) T hQ,hh,
      D,hD,hsupp,?_⟩,rfl⟩)
    have he := congrArg (fun M : Matrix (Fin a) (Fin a) ℝ => T*M*T.transpose) hzero
    change Y Q z*D*(Y Q z).transpose = -(T*g z.2*T.transpose)
    rw [show Y Q z = T*B z from realJointFrame_mul idx ord T H (raw z),Matrix.transpose_mul]
    simpa only [B,Matrix.mul_assoc,Matrix.mul_neg,Matrix.neg_mul] using he
  · exact Or.inl ⟨z.2,hz.2,hreg⟩

end JointProjection

section Physical

open CriticalEmbedding.Incidence Manifold
open scoped AtlasParameterInstances

variable {E H M B₀ O U A L B R J N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype O] [Fintype U]
  [Fintype A] [Fintype L] [Fintype B] [Fintype R] [Fintype J] [Fintype N] [Countable B₀]
  {n p q v a : ℕ}

/-- The same finite numerical and scalar perturbation passes all sparse
graphs within the total budget, all material points and all members of
a countable prescribed real test library. The metric in each comparison
is obtained by restricting the chart tensor to that same test plane. -/
theorem ae_physicalAffineMetricLibrary (C : ℕ)
    (hn : max 600 (max (inertiaSquareRootReserve C).choose (largeProjectedSparseRealBill C).choose) ≤ n)
    (ha : n-2 ≤ a) (idx : FullJointCells O U A L B R J n ≃ Fin q) (ord : Fin v ≃ RegisteredNames O A B J)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (r : Fin (selectedRegisterWidth n) ↪ R) (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] (JointNumberSpace O U A L B R × FiniteJetParameters atlas N))
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) (plane : B₀ → Matrix (Fin a) (Fin n) ℝ)
    (hplane : ∀ j, (plane j).rank = a)
    (g : atlas.centers → E → Matrix (Fin n) (Fin n) ℝ) (hgs : ∀ c x, (g c x).IsSymm)
    (hg : ∀ c : atlas.centers, ContDiffOn ℝ ∞ (g c) (extChartAt I (c : M)).target)
    (hpos : ∀ c : atlas.centers, ∀ x ∈ (extChartAt I (c : M)).target, (g c x).PosDef) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ c : atlas.centers,
      ∀ x ∈ (extChartAt I (c : M)).target, ∀ j : B₀, ∀ star : Fin v → Finset (Fin v),
      (∑ i, (star i).card) ≤ C*n*(Nat.sqrt n+1) →
      let α := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding
        (c : M) ((coords t).2,x)
      let Y := plane j * realSparseMaterialColumns ord (coords t).1 α
      ∀ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm → (∀ i b, b ∉ star i → D i b = 0) →
        Y*D*Y.transpose ≠ -(plane j*g c x*(plane j).transpose) := by
  let S := {s : Fin v → Finset (Fin v) // (∑ i, (s i).card) ≤ C*n*(Nat.sqrt n+1)}
  let V := fun c : atlas.centers => (extChartAt I (c : M)).target
  let raw := fun c : atlas.centers => affineJointRealJet idx atlas coords f₀ b names (c : M)
  let Y := fun (c : atlas.centers) (j : B₀) (z : (Fin p → ℝ) × E) => realJointFrame idx ord (plane j) (raw c z)
  let G := fun (c : atlas.centers) (j : B₀) (x : E) => plane j*g c x*(plane j).transpose
  let bad := fun (c : atlas.centers) (j : B₀) (s : S) => Prod.fst '' {z ∈ univ ×ˢ V c |
    ∃ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm ∧ (∀ i u, u ∉ s.val i → D i u = 0) ∧
      Y c j z*D*(Y c j z).transpose = -(G c j z.2)}
  have hE : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have hbad (c : atlas.centers) (j : B₀) (s : S) : volume (bad c j s) = 0 := by
    have hs := affineJointRealJet_regular idx atlas coords f₀ hf b names (c : M)
    have hsym (x : E) : (G c j x).IsSymm := by
      change (plane j*g c x*(plane j).transpose).transpose = plane j*g c x*(plane j).transpose
      have h := hgs c x
      change (g c x).transpose = g c x at h
      simp only [Matrix.transpose_mul,Matrix.transpose_transpose,h,Matrix.mul_assoc]
    exact jointAffineMetric_projection_null C hn idx ord o l r (plane j) (hplane j) ha s.val s.property
      (V c) (isOpen_extChartAt_target (I := I) (c : M)) (G c j) hsym
      (contDiffOn_metricCongruence _ _ (hg c) (plane j))
      (fun x hx => restrictedMetric_posDef _ (hpos c x hx) _ (hplane j)) (raw c) hs.1 hs.2 (by omega)
  have all : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ c : atlas.centers, ∀ j : B₀, ∀ s : S, t ∉ bad c j s :=
    ae_all_iff.mpr fun c => ae_all_iff.mpr fun j => ae_all_iff.mpr fun s =>
      measure_eq_zero_iff_ae_notMem.mp (hbad c j s)
  filter_upwards [all] with t ht
  intro c x hx j star hstar α y D hD hsupport hzero
  apply ht c j ⟨star,hstar⟩
  refine ⟨(t,x),⟨⟨mem_univ _,hx⟩,D,hD,hsupport,?_⟩,rfl⟩
  change realJointFrame idx ord (plane j) (assemblePhysicalJet idx ((coords t).1,α))*D*
    (realJointFrame idx ord (plane j) (assemblePhysicalJet idx ((coords t).1,α))).transpose = _
  rw [realJointFrame_physical]
  exact hzero

end Physical

end CriticalEmbedding.Coefficients
