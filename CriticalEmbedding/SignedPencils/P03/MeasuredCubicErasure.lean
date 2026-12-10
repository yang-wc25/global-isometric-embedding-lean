import CriticalEmbedding.SignedPencils.P03.MovingMeasuredStressForms
import CriticalEmbedding.Coefficients.MaskedSpan
import CriticalEmbedding.Coefficients.MaterialRawScores

/-!
# Erasures of the measured cubic square columns

Pass from the deletion test and the positive-coupling score floor on
the original material coefficients to the dual of the held pencil.
The covectors are the images of the integer rows under the derivative
of one register map.  Finite row minors and both label counts are
computed before passing to a chart of the cubic failure cone.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Submodule Module CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open SignedPencilScratch
open scoped BigOperators Topology

section CharacterPlane

variable {J K X : Type*} [Fintype J] [Fintype K] [AddCommGroup X] [Module ℝ X]
    {n p : ℕ}

/-- Apply the derivative of the same register array to all the coefficient
rows, in the material basis used to measure the stress. -/
def characterMaterialMap (b : Basis (Fin n) ℝ X) (reg : Fin p → K)
    (jets : K → ℝ × (Fin n → ℝ)) : (Fin p → ℝ) →ₗ[ℝ] X :=
  b.equivFun.symm.toLinearMap.comp
    (∑ j : Fin p, (LinearMap.proj j : (Fin p → ℝ) →ₗ[ℝ] ℝ).smulRight (jets (reg j)).2)

/-- The coefficient rows after transport into their common physical plane. -/
def characterMaterialVector (F : (Fin p → ℝ) →ₗ[ℝ] X) (A : Matrix J (Fin p) ℤ)
    (j : J) : F.range :=
  F.rangeRestrict (fun a => (A j a : ℝ))

@[simp] theorem characterMaterialMap_row (b : Basis (Fin n) ℝ X) (reg : Fin p → K)
    (jets : K → ℝ × (Fin n → ℝ)) (a : Fin p → ℤ) :
    b.equivFun (characterMaterialMap b reg jets (fun i => (a i : ℝ))) =
      characterJetFirst a reg jets := by
  classical
  change b.equivFun (b.equivFun.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  funext i
  simp [LinearMap.sum_apply, LinearMap.smulRight_apply, Finset.sum_apply,
    characterJetFirst_apply, smul_eq_mul]

theorem characterMaterialPlane_finrank (F : (Fin p → ℝ) →ₗ[ℝ] X) :
    finrank ℝ F.range ≤ p := by
  have h := F.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h
  omega

theorem characterMaterialVector_full_span (F : (Fin p → ℝ) →ₗ[ℝ] X)
    (A : Matrix J (Fin p) ℤ)
    (hminor : ∀ e : Fin p ↪ J, ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0)
    (L : Finset J) (hL : L.card=p) :
    span ℝ (characterMaterialVector F A '' (L : Set J))=⊤ := by
  classical
  let e : Fin p ≃ L := (Fintype.equivFinOfCardEq (by simpa using hL : Fintype.card L=p)).symm
  let inj : Fin p ↪ J := e.toEmbedding.trans (Function.Embedding.subtype _)
  let rows : Fin p → Fin p → ℝ := fun i j => (A (inj i) j : ℝ)
  have hi : LinearIndependent ℝ rows := Matrix.linearIndependent_rows_of_det_ne_zero (hminor inj)
  have hs := hi.span_eq_top_of_card_eq_finrank' (by simp)
  have himage : characterMaterialVector F A '' (L : Set J)=F.rangeRestrict '' (range rows) := by
    ext v
    constructor
    · rintro ⟨i,hi,rfl⟩
      refine ⟨rows (e.symm ⟨i,hi⟩), ⟨_,rfl⟩, ?_⟩
      have h : inj (e.symm ⟨i,hi⟩)=i := congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)
      simp only [rows,h,characterMaterialVector]
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨inj i,(e i).property,rfl⟩
  rw [himage,← Submodule.map_span,hs,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (fun ⟨x,hx⟩ => by
    obtain ⟨a,ha⟩ := hx
    exact ⟨a,Subtype.ext ha⟩)

end CharacterPlane

section MeasuredSquares

variable {J X : Type*} [Fintype J] [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] {n : ℕ}

private local instance mceSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- A vanishing family of the actual held evaluations has trivial
annihilator precisely when it spans the whole held dual. -/
theorem heldCubicSquare_span_of_separating (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
    (P : Submodule ℝ X) (v : J → P) (mask : J → ℝ) (L : Finset J)
    (h : ∀ w : W, (∀ j∈L, mask j * (w : LinearMap.BilinForm ℝ X) (v j : X) (v j : X)=0) → w=0) :
    span ℝ (heldCubicSquare W P v mask '' (L : Set J))=⊤ := by
  let A := span ℝ (heldCubicSquare W P v mask '' (L : Set J))
  have hz : A.dualCoannihilator=⊥ := by
    refine le_antisymm (fun w hw => ?_) bot_le
    change w=0
    apply h w
    intro j hj
    have hm : heldCubicSquare W P v mask j ∈ A := subset_span ⟨j,hj,rfl⟩
    exact (Submodule.mem_dualCoannihilator w).1 hw _ hm
  change A=⊤
  calc
    A = A.dualCoannihilator.dualAnnihilator := Subspace.dualCoannihilator_dualAnnihilator_eq.symm
    _ = ⊤ := by rw [hz,Submodule.dualAnnihilator_bot]

/-- The optional material row on the original stress coordinates. -/
def measuredSquareRow (b : Basis (Fin n) ℝ X) (x : X) : PencilStressCoordinates n →L[ℝ] ℝ :=
  (((pencilStressReading b).flip x).flip x).toContinuousLinearMap

@[simp] theorem measuredSquareRow_apply (b : Basis (Fin n) ℝ X) (x : X)
    (q : PencilStressCoordinates n) : measuredSquareRow b x q=pencilStressReading b q x x := rfl

theorem measuredSquareRow_integer_character (b : Basis (Fin n) ℝ X)
    {K : Type*} [Fintype K] {p : ℕ} (A : Matrix J (Fin p) ℤ)
    (reg : Fin p → K) (jets : K → ℝ × (Fin n → ℝ)) (j : J) (q : PencilStressCoordinates n) :
    measuredSquareRow b (characterMaterialVector (characterMaterialMap b reg jets) A j : X) q =
      dotProduct (optionalCharacterRows A reg jets j) q := by
  change materialStress n q (b.equivFun (characterMaterialMap b reg jets (fun i => (A j i : ℝ))))
    (b.equivFun (characterMaterialMap b reg jets (fun i => (A j i : ℝ)))) = _
  rw [characterMaterialMap_row, ← materialSquareRow_apply] <;> rfl

/-- A fixed coordinate frame identifies the original kernel with the
score kernel.  No lower bound on an individual mask enters this implication. -/
theorem measuredSquare_span_of_masked_floor {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : V ≃ₗ[ℝ] PencilStressCoordinates n)
    (b : Basis (Fin n) ℝ X) (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (P : Submodule ℝ X) (v : J → P) (mask : J → ℝ) (L : Finset J)
    (row : J → V →L[ℝ] ℝ)
    (hrow : ∀ j w, row j w=measuredSquareRow b (v j : X) (E w))
    (κ : ℝ) (hκ : 0 < κ)
    (hfloor : ∀ w : V, B (E w)=0 → κ * ‖w‖^2 ≤ ∑ j∈L, (mask j * row j w)^2) :
    span ℝ (heldCubicSquare (measuredHeldForms b B) P v mask '' (L : Set J))=⊤ := by
  apply heldCubicSquare_span_of_separating
  intro w hw
  obtain ⟨q,rfl⟩ := (measuredHeldEquiv b B).surjective w
  let t := E.symm (q : PencilStressCoordinates n)
  have ht : E t=q.val := E.apply_symm_apply q.val
  have hB : B (E t)=0 := by rw [ht]; exact q.property
  have hz : ∑ j∈L, (mask j * row j t)^2=0 := Finset.sum_eq_zero fun j hj => by
    rw [hrow,ht]
    change (mask j * pencilStressReading b q.val (v j : X) (v j : X))^2=0
    rw [show mask j * pencilStressReading b q.val (v j : X) (v j : X)=0 from hw j hj,zero_pow (by decide)]
  have hq : t=0 := by
    by_contra hne
    have hk := hfloor t hB
    rw [hz] at hk
    exact (not_lt_of_ge hk) (mul_pos hκ (pow_pos (norm_pos_iff.mpr hne) 2))
  have hc : q=0 := Subtype.ext (ht.symm.trans (by simp [hq]))
  rw [hc]; exact Subtype.ext (LinearMap.map_zero (pencilStressReading b))

end MeasuredSquares

section Installed

variable {J X M S A : Type*} [Fintype J] [Fintype S] [TopologicalSpace M]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] {n d k m : ℕ}

/-- On the installed master table, a surviving nonzero square reading
comes directly from spatial raw deletion applied outside the active site
names. Optional entries in the list retain their original mask. -/
theorem measuredSquare_span_of_master_deletion
    (b : Basis (Fin n) ℝ X) (foot : A → M) (target : S → Fin (verticalSlotCount n))
    (χ : S → M → ℝ)
    (pair : M → Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (PencilStressCoordinates n →L[ℝ] ℝ))
    (old : M → Fin (verticalSlotCount n) → Matrix (Fin d) (Fin d) ℝ)
    (β : M → J → X) (receiver : Fin (verticalSlotCount n) → Fin 2)
    (diag : A → Fin (verticalSlotCount n) → ℝ) (hdiag : ∀ a i, diag a i ≠ 0)
    (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ)
    (detector : Fin (verticalSlotCount n) → Fin m → ℝ)
    (harmonic : A → Fin 2 → Fin k → Matrix (Fin d) (Fin d) ℝ)
    (maxErased rawSize : ℕ)
    (hsite : ∀ x, (activeSiteNames χ x).card ≤ maxErased)
    (hraw : RawDeletionExclusion (fun x i q => pair x (old x i) q)
      (fun x j q => measuredSquareRow b (β x j) q) maxErased rawSize)
    (a : A) (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (hB : ∀ q i, B q i=masterHeldReading foot target χ pair old receiver diag δ code detector harmonic a q i)
    (P : Submodule ℝ X) (v : J → P) (hv : ∀ j, (v j : X)=β (foot a) j)
    (mask : J → ℝ) (L : Finset J) (hL : rawSize ≤ L.card) (hmask : ∀ j∈L, mask j ≠ 0) :
    span ℝ (heldCubicSquare (measuredHeldForms b B) P v mask '' (L : Set J))=⊤ := by
  classical
  obtain ⟨T,hTL,hT⟩ := Finset.exists_subset_card_eq hL
  apply heldCubicSquare_span_of_separating
  intro w hw
  obtain ⟨q,rfl⟩ := (measuredHeldEquiv b B).surjective w
  have hq : q.val=0 := by
    by_contra hne
    have hz (i) : masterHeldReading foot target χ pair old receiver diag δ code detector harmonic
        a q.val i=0 := (hB q.val i).symm.trans (congrFun (show B q.val=0 from q.property) i)
    obtain ⟨j,hj,hvalue⟩ := detects_actual_master_kernel foot target χ pair old
      (fun x j => measuredSquareRow b (β x j)) receiver diag hdiag δ code detector harmonic
      maxErased rawSize hsite hraw a q.val hz hne T hT
    apply hvalue
    rw [← hv j]
    exact (mul_eq_zero.mp (hw j (hTL hj))).resolve_left (hmask j (hTL hj))
  have he : q=0 := Subtype.ext hq
  rw [he]; exact Subtype.ext (LinearMap.map_zero (pencilStressReading b))

/-- Finiteness of the label set and compactness of the material mark
give the same loss bound throughout one coupling interval. Apply the
joint score floor to scalar identity readings on lists of size loss+1. -/
theorem measured_maskLoss_interval [TopologicalSpace A] [CompactSpace A] [DecidableEq J]
    (U : Set ℝ) (hU : U ∈ nhds (0 : ℝ)) (mask : ℝ × A → J → ℝ)
    (hm : ∀ j, ContinuousOn (fun t => mask t j) (U ×ˢ univ)) (loss : ℕ)
    (hloss : ∀ a, (Finset.univ.filter fun j => mask (0,a) j=0).card ≤ loss) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, |ε| ≤ r → ∀ a, (Finset.univ.filter fun j => mask (ε,a) j=0).card ≤ loss := by
  classical
  let D : ℝ × A → ℝ →L[ℝ] ℝ := fun _ => 0
  let row : ℝ × A → J → ℝ →L[ℝ] ℝ := fun _ _ => ContinuousLinearMap.id ℝ ℝ
  have hdet (a : A) (q : ℝ) (_ : D (0,a) q=0) (hne : q ≠ 0)
      (L : Finset J) (hL : L.card=1) : ∃ i ∈ L, row (0,a) i q ≠ 0 := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
    exact ⟨i,hi,hne⟩
  obtain ⟨κ,hκ,r,hr,hf⟩ := coupledMaskedListFloors U hU D row mask continuousOn_const
    (fun _ => continuousOn_const) hm 1 loss (loss+1) (by omega) hloss hdet
  refine ⟨r,hr,?_⟩
  intro ε hε a
  by_contra! hlarge
  obtain ⟨L,hsub,hcard⟩ := Finset.exists_subset_card_eq (show loss+1 ≤
    (Finset.univ.filter fun j => mask (ε,a) j=0).card by omega)
  have hsum : ∑ i∈L, (mask (ε,a) i * row (ε,a) i 1)^2=0 := Finset.sum_eq_zero fun i hi => by
    rw [(Finset.mem_filter.mp (hsub hi)).2]
    norm_num
  have hz := (hf ε hε).2 L hcard a (1 : ℝ) rfl
  rw [hsum] at hz
  exact (not_le_of_gt hκ) (by simpa using hz)

/-- Positive coupling may change the kernel, the basis, every mask and the
optional covectors. A single interval and floor apply at every material
point. Each original coefficient kernel is identified with the same
coupled one on which the compact floor was established. -/
theorem installed_interval_measuredSquare_span
    [TopologicalSpace A] [CompactSpace A] [DecidableEq J]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (foot : A → M) (target : S → Fin (verticalSlotCount n)) (χ : S → M → ℝ)
    (pair : M → Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (V →L[ℝ] ℝ))
    (old : M → Fin (verticalSlotCount n) → Matrix (Fin d) (Fin d) ℝ)
    (optional : M → J → V →L[ℝ] ℝ) (receiver : Fin (verticalSlotCount n) → Fin 2)
    (diag : A → Fin (verticalSlotCount n) → ℝ) (hdiag : ∀ a i, diag a i ≠ 0) (δ : ℝ)
    (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin (verticalSlotCount n) → Fin m → ℝ)
    (harmonic : A → Fin 2 → Fin k → Matrix (Fin d) (Fin d) ℝ)
    (maxErased rawSize loss listSize : ℕ) (hbudget : rawSize+loss ≤ listSize)
    (hsite : ∀ x, (activeSiteNames χ x).card ≤ maxErased)
    (hraw : RawDeletionExclusion (fun x i q => pair x (old x i) q)
      (fun x j q => optional x j q) maxErased rawSize)
    (U : Set ℝ) (hU : U ∈ nhds (0 : ℝ))
    (table : ℝ × A → V →L[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (row : ℝ × A → J → V →L[ℝ] ℝ) (mask : ℝ × A → J → ℝ)
    (htable : ContinuousOn table (U ×ˢ univ)) (hr : ∀ j, ContinuousOn (fun t => row t j) (U ×ˢ univ))
    (hm : ∀ j, ContinuousOn (fun t => mask t j) (U ×ˢ univ))
    (hmaster : ∀ a q i, table (0,a) q i=masterHeldReading foot target χ pair old receiver diag δ
      code detector harmonic a q i)
    (hopt : ∀ a j, row (0,a) j=optional (foot a) j)
    (hloss : ∀ a, (Finset.univ.filter fun j => mask (0,a) j=0).card ≤ loss) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, |ε| ≤ r → ε∈U ∧ ∀ a : A, (Finset.univ.filter fun j => mask (ε,a) j=0).card ≤ loss ∧
      ∀ L : Finset J, L.card=listSize →
      ∀ (E : V ≃ₗ[ℝ] PencilStressCoordinates n) (b : Basis (Fin n) ℝ X)
        (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)),
      (∀ v, B (E v)=table (ε,a) v) → ∀ (P : Submodule ℝ X) (v : J → P),
      (∀ j w, row (ε,a) j w=measuredSquareRow b (v j : X) (E w)) →
      span ℝ (heldCubicSquare (measuredHeldForms b B) P v (mask (ε,a)) '' (L : Set J))=⊤ := by
  obtain ⟨κ,hκ,r,hradius,hfloor⟩ := master_masked_floor_interval foot target χ pair old optional receiver
    diag hdiag δ code detector harmonic maxErased rawSize loss listSize hbudget hsite hraw U hU
    table row mask htable hr hm hmaster hopt hloss
  obtain ⟨r',hr',hmask⟩ := measured_maskLoss_interval U hU mask hm loss hloss
  refine ⟨min r r',lt_min hradius hr',?_⟩
  intro ε hε
  obtain ⟨hεU,hf⟩ := hfloor ε (le_trans hε (min_le_left _ _))
  refine ⟨hεU,fun a => ⟨hmask ε (le_trans hε (min_le_right _ _)) a,?_⟩⟩
  intro L hL E b B he P v hv
  apply measuredSquare_span_of_masked_floor E b B P v (mask (ε,a)) L (row (ε,a)) hv κ hκ
  intro q hq
  exact hf L hL a q ((he q).symm.trans hq)

end Installed

section AffineMaterial

open Manifold
open scoped ContDiff AtlasParameterInstances

variable {E H M N K J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [Fintype N] [Fintype K] [Fintype J] {n p r : ℕ}

/-- The raw deletion property returned by the global affine material
election acts directly on the masked held dual at that same chart mark.
On retained names the measured table may have a different nonzero
diagonal at every label. The erased names are unrestricted. -/
theorem affineChart_deletions_span_measured_squares
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (b : Basis (Fin n) ℝ E) (c : M)
    (protectedNames : Finset (Fin (verticalSlotCount n)))
    (names : K ⊕ OrdinaryScoreName protectedNames ↪ N) (chars : Matrix J (Fin r) ℤ) (reg : Fin r → K)
    (old : E × (K → ℝ × (Fin n → ℝ)) → Fin (verticalSlotCount n) → PencilStressCoordinates n)
    (maxErased : ℕ) (t : Fin p → ℝ)
    (hraw : AffineChartRawDeletion A coords f₀ b c protectedNames names chars reg old maxErased t)
    (x : (extChartAt I c).target) :
    let jet := affineMaterialReadings A coords f₀ b c (t,x.val)
    let spec := specialJetReadout names jet
    let F := characterMaterialMap b reg spec
    let v := characterMaterialVector F chars
    ∀ (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
      (erased : Finset (Fin (verticalSlotCount n))), erased.card ≤ maxErased →
    ∀ diag : Fin (verticalSlotCount n) → ℝ, (∀ j∉erased, diag j ≠ 0) →
    (∀ j∉erased, ∀ q, B q j=diag j * actualRawHeldScore protectedNames names (materialStress n)
      jet (old (x.val,spec)) j q) →
    ∀ (mask : J → ℝ) (L : Finset J), (123*n+39)/40 ≤ L.card →
    (∀ j∈L, mask j ≠ 0) → span ℝ (heldCubicSquare (measuredHeldForms b B) F.range v mask '' (L : Set J))=⊤ := by
  classical
  intro jet spec F v B erased hcard diag hd hb mask L hL hm
  obtain ⟨T,hTL,hT⟩ := Finset.exists_subset_card_eq hL
  apply heldCubicSquare_span_of_separating
  intro w hw
  obtain ⟨q,rfl⟩ := (measuredHeldEquiv b B).surjective w
  have hz : q.val=0 := by
    apply hraw x erased hcard T hT q.val
    · intro i hi
      have hzero := congrFun (show B q.val=0 from q.property) i
      rw [hb i hi] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (hd i hi)
    · intro i hi
      dsimp only
      rw [← measuredSquareRow_integer_character b chars reg spec i q.val]
      exact (mul_eq_zero.mp (hw i (hTL hi))).resolve_left (hm i (hTL hi))
  have he : q=0 := Subtype.ext hz
  rw [he]; exact Subtype.ext (LinearMap.map_zero (pencilStressReading b))

/-- At the actual material chart the row on held coefficients is the
square of the derivative of the single nominated affine scalar lift. -/
theorem affineChart_measuredSquareRow_eq_material_derivative
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (b : Basis (Fin n) ℝ E) (c : M) (protectedNames : Finset (Fin (verticalSlotCount n)))
    (names : K ⊕ OrdinaryScoreName protectedNames ↪ N) (chars : Matrix J (Fin r) ℤ)
    (reg : Fin r → K) (t : Fin p → ℝ) (x : (extChartAt I c).target) (i : J)
    (q : PencilStressCoordinates n) :
    let spec := specialJetReadout names (affineMaterialReadings A coords f₀ b c (t,x.val))
    let F := characterMaterialMap b reg spec
    let scalar := fun y => dotProduct (fun j => (chars i j : ℝ)) (fun j =>
      affineGlobalField A f₀ (coords t) (names (Sum.inl (reg j))) ((extChartAt I c).symm y))
    let first := fun j => fderiv ℝ scalar x.val (b j)
    measuredSquareRow b (characterMaterialVector F chars i : E) q=materialStress n q first first := by
  exact (measuredSquareRow_integer_character b chars reg _ i q).trans
    (affine_optionalCharacterRows_eq_square A coords f₀ hf b c protectedNames names chars reg t x.val x.property i q)

end AffineMaterial

section RegisterCounts

variable {J : Type*} [Fintype J]

/-- The fixed label budget applies to the masks that survive at the
actual coupling parameter. Both ceiling functions refer to the same n. -/
theorem measured_active_character_budget {n loss cost : ℕ} (mask : J → ℝ)
    (hJ : Fintype.card J=4*n) (hn : 6400*(cost+1) ≤ n) (hloss : loss^2 ≤ cost*n)
    (hmask : (Finset.univ.filter fun j => mask j=0).card ≤ loss) :
    (123*n+39)/40+loss ≤ (31*n+9)/10 ∧
    (31*n+9)/10+n/20 ≤ (Finset.univ.filter fun j => mask j ≠ 0).card+1 := by
  classical
  have hd := maskBudget_of_squared hn hloss
  have hcount : (Finset.univ.filter fun j => mask j=0).card +
      (Finset.univ.filter fun j => mask j ≠ 0).card=4*n := by
    simpa only [Finset.card_univ,hJ] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => mask j=0))
  exact ⟨fixedScoreListBudget (by omega) hd,by omega⟩

end RegisterCounts

section Cone

variable {J K V X Y : Type*} [Fintype J] [Fintype K]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] {n : ℕ}

private local instance mceSubBilinAddCommGroup2 (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- In the physically elected frame the inputs for the common label
plane, general position, counts, and masked erasure come from the true
register jets, integer row minors and the original coupled score floor. -/
theorem measuredCubicCone_of_character_scores
    (E : V ≃ₗ[ℝ] PencilStressCoordinates n)
    (basis : Basis (Fin n) ℝ X) (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (D : B.ker →ₗ[ℝ] Y) (A : Matrix J (Fin (n/20)) ℤ)
    (reg : Fin (n/20) → K) (jets : K → ℝ × (Fin n → ℝ))
    (mask : J → ℝ) (hminor : ∀ e : Fin (n/20) ↪ J, ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0)
    (hJ : Fintype.card J=4*n) (loss cost : ℕ) (hn : 6400*(cost+1) ≤ n)
    (hcost : loss^2 ≤ cost*n) (hmask : (Finset.univ.filter fun i => mask i=0).card ≤ loss)
    (κ : ℝ) (hκ : 0 < κ)
    (hfloor : ∀ L : Finset J, L.card=(31*n+9)/10 → ∀ q : V, B (E q)=0 →
      κ * ‖q‖^2 ≤ ∑ i∈L, (mask i * dotProduct (optionalCharacterRows A reg jets i) (E q))^2) :
    let F := characterMaterialMap basis reg jets
    let W := measuredHeldForms basis B
    let C := measuredHeldResidual basis B D
    let β := fun j => (characterMaterialVector F A j : X)
    measuredCubicConeConclusion W C β mask n (n/20) ((31*n+9)/10) (n/20) →
    ∀ J₀ R : ℕ, (∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J₀) →
      (∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y) ≤ J₀) →
      (∀ w : C.ker, w ≠ 0 → R ≤ finrank ℝ (kernelForm W C w).range) →
      96*4+finrank ℝ X < (n-1-96*96)+R → 96*4+J₀ < n-1-96*96 →
      MaterialCubicConicCharts W C F.range β mask 96 := by
  classical
  letI : FiniteDimensional ℝ V := FiniteDimensional.of_injective E.toLinearMap E.injective
  intro F W C β hcone j₀ R hsingle hdouble hrank hr hj
  let P := F.range
  let v := characterMaterialVector F A
  let row (i : J) : V →L[ℝ] ℝ :=
    (measuredSquareRow basis (v i : X)).comp E.toContinuousLinearEquiv.toContinuousLinearMap
  refine hcone P v (fun _ => rfl) (characterMaterialPlane_finrank F)
    (characterMaterialVector_full_span F A hminor)
    (measured_active_character_budget mask hJ hn hcost hmask).2 ?_
    j₀ R hsingle hdouble hrank hr hj
  intro L hL _
  apply measuredSquare_span_of_masked_floor E basis B P v mask L row (fun _ _ => rfl) κ hκ
  intro q hq
  have hrw (i : J) : row i q=dotProduct (optionalCharacterRows A reg jets i) (E q) :=
    measuredSquareRow_integer_character basis A reg jets i (E q)
  simpa only [hrw] using hfloor L hL q hq

end Cone

end CriticalEmbedding.SignedPencils.P03
