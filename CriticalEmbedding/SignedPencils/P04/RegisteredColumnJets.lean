import CriticalEmbedding.SignedPencils.P04.RegisteredMaterialStack

/-! # The native spatial derivative of the primitive registered columns

The same constant reconstruction applies to the row values and to all
their spatial derivatives. Both errors are controlled by the maximum
of finitely many actual column errors at the observation.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open CriticalEmbedding.Installation CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Convergence CriticalEmbedding.NewBatch06
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open scoped BigOperators Classical

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n q m s v d p : ℕ} {S F Reg Lab Donor Copy : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype Lab] [Fintype Donor] [Fintype Copy]

def registeredColumnReconstruction (b : Basis (Fin n) ℝ (Eu n)) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (T : Eu q →L[ℝ] F) : (Fin ((n+1).choose 2) → Eu q) →L[ℝ] (S →L[ℝ] F) :=
  let src := (registeredStressCoordinates b j).toContinuousLinearEquiv
  ∑ h : Fin ((n+1).choose 2), (ContinuousLinearMap.smulRightL ℝ S F
    ((ContinuousLinearMap.proj h).comp src.toContinuousLinearMap)).comp (T.comp (ContinuousLinearMap.proj h))

private theorem registeredColumnReconstruction_single (b : Basis (Fin n) ℝ (Eu n))
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (T : Eu q →L[ℝ] F)
    (p : Fin ((n+1).choose 2) → Eu q) (i : Fin ((n+1).choose 2)) :
    registeredColumnReconstruction b j T p ((registeredStressCoordinates b j).symm (Pi.single i 1)) = T (p i) := by
  simp only [registeredColumnReconstruction,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply]
  change (∑ h, registeredStressCoordinates b j ((registeredStressCoordinates b j).symm (Pi.single i 1)) h • T (p h)) = _
  rw [LinearEquiv.apply_symm_apply]
  simp [Pi.single_apply]

/-- Reconstruction for arbitrary stresses uses precisely the primitive
columns already computed from the material squares and the packet. -/
theorem registeredReferenceShape_reconstruction (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (b : Basis (Fin n) ℝ (Eu n))
    (P : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ) (y : Eu n) (T : Eu q →L[ℝ] F) :
    T.comp (registeredReferenceShape j w f rows slots b P first y) =
      registeredColumnReconstruction b j T (registeredMaterialColumn w f rows slots b P first y) := by
  let src := registeredStressCoordinates b j
  let C := T.comp (registeredReferenceShape j w f rows slots b P first y)
  let col := registeredMaterialColumn w f rows slots b P first y
  let «D» := registeredColumnReconstruction b j T col
  have single (h : Fin ((n+1).choose 2)) : C (src.symm (Pi.single h 1)) = «D» (src.symm (Pi.single h 1)) := by
    change T (registeredReferenceShape j w f rows slots b P first y _) = _
    rw [registeredReferenceShape_material_column]
    exact (registeredColumnReconstruction_single b j T col h).symm
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨t,rfl⟩ := src.symm.surjective z
  have expand : (∑ i, t i • Pi.single i (1 : ℝ)) = t := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  change C (src.symm t) = «D» (src.symm t)
  rw [← expand]
  simp only [map_sum,map_smul,single]

/-- Per-column spatial differentials produce the derivative of the
complete reference shape at the same material point and parameters. -/
theorem registeredReferenceShape_hasFDerivAt_columns (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (b : Basis (Fin n) ℝ (Eu n))
    (P : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ) (y : Eu n) (T : Eu q →L[ℝ] F)
    («D» : Fin ((n+1).choose 2) → Eu n →L[ℝ] Eu q)
    (diff : ∀ h, HasFDerivAt (fun z => registeredMaterialColumn w f rows slots b P first z h) («D» h) y) :
    HasFDerivAt (fun z => T.comp (registeredReferenceShape j w f rows slots b P first z))
      ((registeredColumnReconstruction b j T).comp (ContinuousLinearMap.pi «D»)) y := by
  let col := registeredMaterialColumn w f rows slots b P first
  have full : HasFDerivAt col (ContinuousLinearMap.pi «D») y := hasFDerivAt_pi.mpr diff
  have same : (fun z => T.comp (registeredReferenceShape j w f rows slots b P first z)) =
      (registeredColumnReconstruction b j T) ∘ col :=
    funext fun z => registeredReferenceShape_reconstruction j w f rows slots b P first z T
  rw [same]
  exact (registeredColumnReconstruction b j T).hasFDerivAt.comp y full

/-- A single absolute column tolerance handles the shape and the full
operator derivative. The bound is independent of the order in which
the finite stress indices are read. -/
theorem registeredReferenceShape_column_jet_error (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (b : Basis (Fin n) ℝ (Eu n))
    (P : Eu n → Matrix (Fin n) (Fin v) ℝ) (first : Fin s → Fin v → ℝ) (y : Eu n) (T : Eu q →L[ℝ] F)
    («D» : Fin ((n+1).choose 2) → Eu n →L[ℝ] Eu q)
    (diff : ∀ h, HasFDerivAt (fun z => registeredMaterialColumn w f rows slots b P first z h) («D» h) y)
    (a : Fin ((n+1).choose 2) → Eu q) (G : Fin ((n+1).choose 2) → Eu n →L[ℝ] Eu q)
    (ε : ℝ) (hε : 0 ≤ ε)
    (zeroth : ∀ h, ‖registeredMaterialColumn w f rows slots b P first y h - a h‖ ≤ ε)
    (firstOrder : ∀ h, ‖«D» h - G h‖ ≤ ε) :
    let L := registeredColumnReconstruction b j T
    dist (physicalShapeJetAt (fun z => T.comp (registeredReferenceShape j w f rows slots b P first z)) y)
      (L a,L.comp (ContinuousLinearMap.pi G)) ≤ ‖L‖*ε := by
  intro L
  let col := registeredMaterialColumn w f rows slots b P first y
  have value : ‖col-a‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε).mpr zeroth
  have derivative : ‖(ContinuousLinearMap.pi «D»)-(ContinuousLinearMap.pi G)‖ ≤ ε := by
    apply ContinuousLinearMap.opNorm_le_bound _ hε
    intro u
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hε (norm_nonneg u))).mpr
    intro h
    exact ((«D» h-G h).le_opNorm u).trans (mul_le_mul_of_nonneg_right (firstOrder h) (norm_nonneg u))
  let actual := physicalShapeJetAt (fun z => T.comp (registeredReferenceShape j w f rows slots b P first z)) y
  let approx := (L a,L.comp (ContinuousLinearMap.pi G))
  have hd : dist actual approx = ‖actual - approx‖ := dist_eq_norm actual approx
  refine hd.trans_le ?_
  change max ‖T.comp (registeredReferenceShape j w f rows slots b P first y)-L a‖
    ‖fderiv ℝ (fun z => T.comp (registeredReferenceShape j w f rows slots b P first z)) y -
      L.comp (ContinuousLinearMap.pi G)‖ ≤ ‖L‖*ε
  rw [registeredReferenceShape_reconstruction j w f rows slots b P first y T,
    (registeredReferenceShape_hasFDerivAt_columns j w f rows slots b P first y T «D» diff).fderiv]
  change max ‖L col-L a‖ ‖L.comp (ContinuousLinearMap.pi «D»)-L.comp (ContinuousLinearMap.pi G)‖ ≤ ‖L‖*ε
  apply max_le
  · rw [← map_sub]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left value (norm_nonneg L))
  · have eqn : L.comp (ContinuousLinearMap.pi «D»)-L.comp (ContinuousLinearMap.pi G) =
        L.comp (ContinuousLinearMap.pi «D»-ContinuousLinearMap.pi G) := by
      apply ContinuousLinearMap.ext
      intro u
      exact (map_sub L _ _).symm
    rw [eqn]
    exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left derivative (norm_nonneg L))

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registeredReferenceShape_hasFDerivAt_columns
#print axioms CriticalEmbedding.SignedPencils.P04.registeredReferenceShape_column_jet_error
