import CriticalEmbedding.Endpoint.SignedGroupAssembly
import CriticalEmbedding.Coefficients.AbsoluteComplexRank
import CriticalEmbedding.Incidence.FundedSparseInventory
import CriticalEmbedding.Coefficients.CommonSparseSupports
import CriticalEmbedding.Coefficients.BasicRestrictionElection
import CriticalEmbedding.Coefficients.ComplexPrefixFrame

/-!
# Released ordinary squares and the rank of installed stresses

The full-form test uses the independent ordinary names surviving the final
deletion, after releasing the preliminary two-batch reserve. A single real
affine parameter excludes complex stresses on all these lists. On a basic
rank chart the mixed entries and the symmetric complementary block of the
ambient stress are additional independent witness coordinates. Their cost
is included before applying the two-real-equation ordinary normal theorem.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Set Matrix Module Manifold MeasureTheory Coefficients Coefficients.Continuation Incidence
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Phase1 CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open scoped BigOperators Classical ContDiff Topology AtlasParameterInstances TensorProduct

section Dimensions

private theorem symmetricCount_succ (n : ℕ) :
    (n+1+1).choose 2 = (n+1).choose 2 + n+1 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  change (n+1) + (n+1).choose 2 = (n+1).choose 2 + n+1
  omega

/-- The independent off-diagonal entries of the two rectangular symmetric
blocks are paid once. The complementary principal block is symmetric. -/
theorem ordinary_symmetric_split (s k : ℕ) :
    (s+k+1).choose 2 = (s+1).choose 2 + s*k + (k+1).choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (s+k+1).choose 2 + (s+k)+1 := symmetricCount_succ (s+k)
      _ = _ := by rw [ih,symmetricCount_succ k,Nat.mul_succ]; omega

/-- Affine extension coordinates of a restricted symmetric form. No
normalizing scalar is subtracted here, so the zero restriction is covered. -/
def basicExtensionSlots (n s : ℕ) : ℕ := s*(n-s) + (n-s+1).choose 2

/-- The exact affine rank-chart cost plus the symmetric defect is the
ambient count, including ranks zero and full. -/
theorem ordinary_pivot_split {s r : ℕ} (hr : r ≤ s) :
    (r+1).choose 2 + r*(s-r) + symmetricRankCodimension s r = (s+1).choose 2 := by
  have h := ordinary_symmetric_split r (s-r)
  have hsr : r+(s-r) = s := by omega
  have hcd : symmetricRankCodimension s r = (s-r+1).choose 2 := by
    simp only [symmetricRankCodimension, Nat.choose_two_right, Nat.add_sub_cancel]
    rw [Nat.mul_comm]
  rwa [hsr, ← hcd, eq_comm] at h

theorem basicExtensionSlots_exact {n s : ℕ} (hs : s ≤ n) :
    (s+1).choose 2 + basicExtensionSlots n s = (n+1).choose 2 := by
  have h := ordinary_symmetric_split s (n-s)
  rw [show s+(n-s) = n by omega] at h
  unfold basicExtensionSlots
  omega

theorem symmetricRankCodimension_antitone {s r R : ℕ} (hr : r ≤ R) :
    symmetricRankCodimension s R ≤ symmetricRankCodimension s r := by
  unfold symmetricRankCodimension
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul (by omega) (by omega)

/-- The funded-layout position estimate uses 7000022 and the real-slice
deletion allowance uses 13603. Both are absolute integers. -/
def releasedOrdinaryInventory (n m : ℕ) : Prop :=
  (n+1).choose 2 ≤ m + 7013625*n*(Nat.sqrt n+1)

/-- The numerical basic fees already fit on the real-slice tail. To call
the independent affine whole-rank producer also include its stated
absolute threshold for this exact released inventory. -/
def releasedOrdinaryThreshold : ℕ := max realSliceDimensionThreshold (absoluteComplexRankThreshold 7013625)

theorem realSlice_released_root {n : ℕ} (hn : realSliceDimensionThreshold ≤ n) :
    230000000000000*(Nat.sqrt n+1) ≤ n := by
  have hh := realSlice_numericTail hn
  change max (2^40) ((200*(100000000*(13603+1)+128))^2) ≤ n at hh
  have hroot := Nat.le_sqrt'.mpr ((le_max_right _ _).trans hh)
  have h₀ : 230000000000001 ≤ Nat.sqrt n := by omega
  have hm := Nat.mul_le_mul_right (Nat.sqrt n) h₀
  have hsq := Nat.sqrt_le' n
  nlinarith only [hm,h₀,hsq]

private theorem released_codimension {n d : ℕ} (hn : realSliceDimensionThreshold ≤ n) (hd : n ≤ 4010*d) :
    (n+1+n/20) + 7013625*n*(Nat.sqrt n+1) < d*(d+1)/2 := by
  have hlarge := (fixedDimensionThreshold_covers (realSlice_fixed hn)).1
  have hroot := realSlice_released_root hn
  have hcoeff : 32300000*(7013625*(Nat.sqrt n+1)+4) < n := by
    have hs : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    omega
  have hmul := Nat.mul_lt_mul_of_pos_left hcoeff (show 0 < n by omega)
  have hdef := Nat.pow_le_pow_left hd 2
  have hquot : d*(d+1) ≤ 2*(d*(d+1)/2)+1 := by omega
  have hcost : n+1+n/20 ≤ 3*n := by omega
  nlinarith only [hmul,hdef,hquot,hcost,Nat.zero_le d,Nat.zero_le (d^2),Nat.zero_le n]

/-- Full projective ordinary rows on every actual deletion supply the
correct budget for restrictions of all permitted basic dimensions. -/
theorem releasedOrdinary_codim {n m h : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (hm : releasedOrdinaryInventory n m) (hh : h ≤ n+1+n/20) (s : ℕ) (hs : n/400 ≤ s) :
    h + (n+1).choose 2 < m + symmetricRankCodimension s (9*s/10) := by
  have hlarge := (fixedDimensionThreshold_covers (realSlice_fixed hn)).1
  have hdef : n ≤ 4010*(s-9*s/10) := by omega
  have fee := released_codimension hn hdef
  unfold releasedOrdinaryInventory at hm
  unfold symmetricRankCodimension
  omega

/-- With a basic restriction fixed, charge its projective rank coordinates,
the entire mixed block, and the entire complementary symmetric block.
The affine bound is also valid when the restriction has rank zero. -/
theorem releasedOrdinary_basic_fee {n m h s r : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (hm : releasedOrdinaryInventory n m) (hh : h ≤ n+1+n/20) (hmin : n/400 ≤ s)
    (hs : s ≤ n) (hr : r ≤ 9*s/10) :
    h + basicExtensionSlots n s + ((r+1).choose 2 + r*(s-r)) < m := by
  have fee := releasedOrdinary_codim hn hm hh s hmin
  have split := ordinary_pivot_split (s := s) (r := r) (by omega)
  have extSlots := basicExtensionSlots_exact hs
  have mono := symmetricRankCodimension_antitone (s := s) hr
  omega

/-- Real dimensions for an actual chart carrying unrestricted complex
mixed entries, a symmetric complex complementary block and the normalized
nonzero restriction pivot. -/
abbrev BasicComplexExtras (s k : ℕ) :=
  (Fin s → Fin k → ℂ) × ComplexSymmetricCoordinates k

abbrev BasicComplexWitness {r : ℕ} (j : Sym2 (Fin r)) (n s : ℕ) :=
  ComplexStressRankParameters j (s-r) × BasicComplexExtras s (n-s)

theorem basicComplexExtras_realDimension (s k : ℕ) :
    finrank ℝ (BasicComplexExtras s k) = 2*(s*k+(k+1).choose 2) := by
  rw [finrank_real_of_complex, Module.finrank_prod, complexSymmetricCoordinates_finrank]
  have dim : finrank ℂ (Fin s → Fin k → ℂ) = s*k := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fin_fun]
  rw [dim]

theorem basicComplexWitness_realDimension {n s r : ℕ} (j : Sym2 (Fin r)) :
    finrank ℝ (BasicComplexWitness j n s) =
      2*(basicExtensionSlots n s + ((r+1).choose 2 - 1 + r*(s-r))) := by
  rw [Module.finrank_prod, complexStressRankParameters_realDimension, basicComplexExtras_realDimension]
  unfold basicExtensionSlots
  omega

theorem releasedOrdinary_basic_realHost {n m h s r : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (hm : releasedOrdinaryInventory n m) (hh : h ≤ n+1+n/20) (hmin : n/400 ≤ s)
    (hs : s ≤ n) (hr : r ≤ 9*s/10) (j : Sym2 (Fin r)) :
    h + finrank ℝ (BasicComplexWitness j n s) < 2*m ∧
    h + finrank ℝ (BasicComplexExtras s (n-s)) < 2*m := by
  have fee := releasedOrdinary_basic_fee hn hm hh hmin hs hr
  rw [basicComplexWitness_realDimension, basicComplexExtras_realDimension]
  unfold basicExtensionSlots at *
  omega

end Dimensions

section ActualSlots

open Incidence.FundedInventory

variable {n q : ℕ} {A N D : Type*} [Fintype A]

/-- Keep precisely the isolated ordinary atoms whose positions survive
the marked deletion in the original numbered list. -/
def releasedOrdinaryAtoms {hn : 0 < n} (pos : Fin q ≃ FullPositions n hn A) (erased : Finset (Fin q)) :
    Finset A := Finset.univ.filter fun i => ordinarySlot pos i ∉ erased

theorem releasedOrdinaryAtoms_slots {hn : 0 < n} (pos : Fin q ≃ FullPositions n hn A) (erased : Finset (Fin q)) :
    (releasedOrdinaryAtoms pos erased).map (ordinarySlot pos) = ordinarySlots pos \ erased := by
  ext j
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,(Finset.mem_filter.mp hi).2⟩
  · intro h
    obtain ⟨hj,he⟩ := Finset.mem_sdiff.mp h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩

theorem releasedOrdinaryAtoms_inventory {hn : 0 < n} (hq : q = (n-1).choose 2)
    (pos : Fin q ≃ FullPositions n hn A) (erased : D → Finset (Fin q))
    (he : ∀ d, (erased d).card ≤ 13603*n*(Nat.sqrt n+1)) :
    ∀ d, releasedOrdinaryInventory n (releasedOrdinaryAtoms pos (erased d)).card := by
  intro d
  have h := released_family hn hq pos 13603 erased he d
  rw [← releasedOrdinaryAtoms_slots,Finset.card_map] at h
  exact h

/-- The surviving scalar-name injection uses only the names of the
independent ordinary generators. No injection of all funded rows into
the elementary scalar family is required. -/
def releasedAtomNames (raw : A ↪ N) (s : Finset A) : Fin s.card ↪ N :=
  let eqv : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (by simp : Fintype.card ↥s = s.card)).symm
  (eqv.toEmbedding.trans (Function.Embedding.subtype _)).trans raw

end ActualSlots

section Ordinary

variable {E H M N D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  {p n m : ℕ}

def releasedMaterialFirsts (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (b : Basis (Fin n) ℝ E) (names : Fin m ↪ N) (c : M) (z : (Fin p → ℝ) × E) :
    Fin m → Fin n → ℝ := fun i a => affineIndependentFirstMatrix A coords f₀ b names c z a i

def ReleasedComplexOrdinary (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ) (b : Basis (Fin n) ℝ E)
    (count : D → ℕ) (names : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ) : Prop :=
  ∀ (c : A.centers) (x : E), x ∈ (extChartAt I (c : M)).target → ∀ d,
    ∀ P : Matrix (Fin n) (Fin n) ℂ, P ≠ 0 → P.IsSymm →
      (∀ i, complexCoordinateSquare P (releasedMaterialFirsts A coords f₀ b (names d) c (t,x) i) = 0) →
      98*n/100 < P.rank

theorem ae_releasedComplexOrdinary [Countable D] (hn : releasedOrdinaryThreshold ≤ n)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Basis (Fin n) ℝ E)
    (count : D → ℕ) (names : ∀ d, Fin (count d) ↪ N)
    (hinv : ∀ d, releasedOrdinaryInventory n (count d)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ReleasedComplexOrdinary A coords f₀ b count names t := by
  have hd : finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have rank := ae_affineOrdinaryComplexRank (C := 7013625) A coords f₀ hf b count names hd
    ((le_max_right _ _).trans hn) hinv
  filter_upwards [rank] with t ht
  intro c x hx d P hP hs hz
  have h := ht c x hx d P hP hs hz
  omega

/-- The actual funded graph inventory supplies the ordinary names and
the common complex rank election for every member of a deletion family. -/
theorem ae_fundedReleasedComplexOrdinary [Countable D] {V : Type*} [Fintype V] {q : ℕ}
    (hn : releasedOrdinaryThreshold ≤ n) (hnpos : 0 < n) (hq : q = (n-1).choose 2)
    (pos : Fin q ≃ FundedInventory.FullPositions n hnpos V) (raw : V ↪ N)
    (erased : D → Finset (Fin q)) (he : ∀ d, (erased d).card ≤ 13603*n*(Nat.sqrt n+1))
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Basis (Fin n) ℝ E) :
    let atoms := fun d => releasedOrdinaryAtoms pos (erased d)
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ReleasedComplexOrdinary A coords f₀ b
      (fun d => (atoms d).card) (fun d => releasedAtomNames raw (atoms d)) t := by
  intro atoms
  exact ae_releasedComplexOrdinary hn A coords f₀ hf b _ _ (releasedOrdinaryAtoms_inventory hq pos erased he)

/-- Distinguish the original sign-test list from the independent ordinary
list released afterwards. Their affine parameter and base field are the
same. Any other conull requirement, including requirements imposed after
fixing the numerical registers, is carried into the same scalar window. -/
theorem elect_releasedComplexOrdinary_with_inertia [Countable D] {L Site : Type*} [Countable L]
    (hn : releasedOrdinaryThreshold ≤ n) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Basis (Fin n) ℝ E)
    (joint : Fin (2*(n/2)) ↪ N) (basic : Fin (n/20) ↪ N) (color : Fin (2*(n/2)) → Bool)
    (oldCount : L → ℕ) (oldNames : ∀ l, Fin (oldCount l) ↪ N)
    (active : L → Finset Site) (name : Site → Finset (Fin (2*(n/2)))) (siteColor : Site → Fin (fundedColors n))
    (hc : ∀ l, Set.InjOn siteColor (↑(active l) : Set Site))
    (hi : ∀ l, verticalSlotCount n ≤ oldCount l + inertiaBatchSlots n + 13603*(n*ceilSqrt n))
    (hs : ∀ l s, s ∈ (active l).image name → s.card ≤ 2)
    (count : D → ℕ) (names : ∀ d, Fin (count d) ↪ N) (released : ∀ d, releasedOrdinaryInventory n (count d))
    (extra : (Fin p → ℝ) → Prop) (hx : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), extra t)
    (V : Set (FiniteJetParameters A N)) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ t : Fin p → ℝ, coords t ∈ V ∧ extra t ∧ ReleasedComplexOrdinary A coords f₀ b count names t ∧
      MaterialRankInertia I (affineGlobalField A f₀ (coords t)) joint basic color oldCount oldNames active name := by
  have hdim : finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have rank := ae_releasedComplexOrdinary hn A coords f₀ hf b count names released
  have sign := ae_realSliceRankInertia ((le_max_left _ _).trans hn) A coords f₀ hf b hdim joint basic color oldCount oldNames
    active name siteColor hc hi hs
  have ho : IsOpen (coords ⁻¹' V) := hV.preimage coords.continuous
  obtain ⟨u,hu⟩ := hne
  have hnon : (coords ⁻¹' V).Nonempty := ⟨coords.symm u,by simpa using hu⟩
  exact ((frequently_ae_mem_iff.mpr (ho.measure_pos volume hnon).ne').and_eventually (hx.and (rank.and sign))).exists

end Ordinary

section Coordinates

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Write the real and imaginary held forms in a common actual covector
basis. An arbitrary complexification of a real vector space has precisely
these two real components. -/
def ordinaryComplexMatrix (e : Basis (Fin n) ℝ V) (f g : LinearMap.BilinForm ℝ V) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ⟨f (e i) (e j),g (e i) (e j)⟩

theorem ordinaryComplexMatrix_symm (e : Basis (Fin n) ℝ V) (f g : LinearMap.BilinForm ℝ V)
    (hf : ∀ x y, f x y = f y x) (hg : ∀ x y, g x y = g y x) :
    (ordinaryComplexMatrix e f g).IsSymm := by
  ext i j
  exact Complex.ext (hf (e j) (e i)) (hg (e j) (e i))

theorem ordinaryComplexMatrix_eq_zero_iff (e : Basis (Fin n) ℝ V) (f g : LinearMap.BilinForm ℝ V) :
    ordinaryComplexMatrix e f g = 0 ↔ f = 0 ∧ g = 0 := by
  constructor
  · intro h
    constructor
    · apply e.ext
      intro i
      apply e.ext
      exact fun j => congrArg Complex.re (congrFun (congrFun h i) j)
    · apply e.ext
      intro i
      apply e.ext
      exact fun j => congrArg Complex.im (congrFun (congrFun h i) j)
  · rintro ⟨rfl,rfl⟩
    rfl

theorem ordinaryComplexMatrix_decomposition (e : Basis (Fin n) ℝ V) (f g : LinearMap.BilinForm ℝ V) :
    ordinaryComplexMatrix e f g =
      (LinearMap.BilinForm.toMatrix e f).map (algebraMap ℝ ℂ) +
        Complex.I • (LinearMap.BilinForm.toMatrix e g).map (algebraMap ℝ ℂ) := by
  ext i j
  simp only [ordinaryComplexMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    LinearMap.BilinForm.toMatrix_apply, smul_eq_mul]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

/-- Changing an arbitrary real material frame acts by complex congruence.
Both frames can depend on the mark; they do not have to be orthogonal. -/
theorem ordinaryComplexMatrix_congruence (e b : Basis (Fin n) ℝ V) (f g : LinearMap.BilinForm ℝ V) :
    let T := (e.toMatrix b).map (algebraMap ℝ ℂ)
    T.transpose * ordinaryComplexMatrix e f g * T = ordinaryComplexMatrix b f g := by
  let φ := algebraMap ℝ ℂ
  have move (F : LinearMap.BilinForm ℝ V) :=
    congrArg (fun P : Matrix (Fin n) (Fin n) ℝ => P.map φ)
      (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix e b F)
  have single (F : LinearMap.BilinForm ℝ V) :
      ((e.toMatrix b).map φ).transpose * ((LinearMap.BilinForm.toMatrix e F).map φ) * (e.toMatrix b).map φ =
      (LinearMap.BilinForm.toMatrix b F).map φ := by
    have ht : ((e.toMatrix b).map φ).transpose = (e.toMatrix b).transpose.map φ := rfl
    simpa only [Matrix.map_mul, ht] using move F
  rw [ordinaryComplexMatrix_decomposition e, ordinaryComplexMatrix_decomposition b]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [single f,single g]

theorem ordinaryComplexMatrix_rank_independent (e b : Basis (Fin n) ℝ V) (f g : LinearMap.BilinForm ℝ V) :
    (ordinaryComplexMatrix e f g).rank = (ordinaryComplexMatrix b f g).rank := by
  have le (s t : Basis (Fin n) ℝ V) : (ordinaryComplexMatrix t f g).rank ≤ (ordinaryComplexMatrix s f g).rank := by
    rw [← ordinaryComplexMatrix_congruence s t f g]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm (le b e) (le e b)

private theorem scalar_reading_in_basis (e : Basis (Fin n) ℝ V) (f : LinearMap.BilinForm ℝ V) (x y : V) :
    coordinateStress n (LinearMap.BilinForm.toMatrix e f) (e.equivFun x) (e.equivFun y) = f x y := by
  let P := LinearMap.BilinForm.toMatrix e f
  calc
    _ = ∑ i, ∑ j, e.repr x i * P i j * e.repr y j := by
      rw [coordinateStress_apply,Module.Basis.equivFun_apply,Module.Basis.equivFun_apply]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = Matrix.toBilin e P x y := (Matrix.toBilin_apply e P x y).symm
    _ = _ := by rw [show P = LinearMap.BilinForm.toMatrix e f by rfl,Matrix.toBilin_toMatrix]

theorem ordinaryComplexSquare_zero (e : Basis (Fin n) ℝ V) (f g : LinearMap.BilinForm ℝ V) (x : V) :
    complexCoordinateSquare (ordinaryComplexMatrix e f g) (e.equivFun x) = 0 ↔ f x x = 0 ∧ g x x = 0 := by
  let P : ComplexRectBlock n n := fun i j ↦ ordinaryComplexMatrix e f g i j
  have hr : complexRealPartMap n P = (fun i j ↦ LinearMap.BilinForm.toMatrix e f i j) := by
    funext i j
    rw [complexRealPartMap_apply, LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hi : complexImagPartMap n P = (fun i j ↦ LinearMap.BilinForm.toMatrix e g i j) := by
    funext i j
    rw [complexImagPartMap_apply, LinearMap.BilinForm.toMatrix_apply]
    rfl
  have h := complexCoordinateSquare_zero_parts P (e.equivFun x)
  rw [hr,hi] at h
  change complexCoordinateSquare P (e.equivFun x) = 0 ↔
    coordinateStress n (LinearMap.BilinForm.toMatrix e f) (e.equivFun x) (e.equivFun x) = 0 ∧
    coordinateStress n (LinearMap.BilinForm.toMatrix e g) (e.equivFun x) (e.equivFun x) = 0 at h
  rw [scalar_reading_in_basis,scalar_reading_in_basis] at h
  exact h

theorem ordinaryComplexified_rank {I J : Type*} [Fintype I] [Fintype J] (P : Matrix I J ℝ) :
    (P.map (algebraMap ℝ ℂ)).rank = P.rank := by
  classical
  let φ := algebraMap ℝ ℂ
  obtain ⟨i,j,h⟩ := existsRectangularMinorOfLE (P.map φ) le_rfl
  have heq : ((P.map φ).submatrix i j).det = φ (P.submatrix i j).det := (φ.map_det _).symm
  have hnz : (P.submatrix i j).det ≠ 0 := by
    intro hz
    exact h (by rw [heq,hz,map_zero])
  have hr := Matrix.rank_of_det_ne_zero hnz
  rw [Fintype.card_fin] at hr
  exact le_antisymm (hr.symm.le.trans (P.rank_submatrix_le i j)) (realMatrixRank_le_complexRank P)

theorem ordinaryComplexMatrix_realRank (e : Basis (Fin n) ℝ V) (f : LinearMap.BilinForm ℝ V)
    (hs : ∀ x y, f x y = f y x) :
    (ordinaryComplexMatrix e f 0).rank = finrank ℝ f.range := by
  have h : ordinaryComplexMatrix e f 0 = (LinearMap.BilinForm.toMatrix e f).map (algebraMap ℝ ℂ) := by
    ext i j
    apply Complex.ext <;> simp [ordinaryComplexMatrix, LinearMap.BilinForm.toMatrix_apply]
  rw [h,ordinaryComplexified_rank]
  have hm : LinearMap.BilinForm.toMatrix e f = LinearMap.toMatrix e e.dualBasis f := by
    ext i j
    rw [LinearMap.toMatrix_apply,Module.Basis.dualBasis_repr,LinearMap.BilinForm.toMatrix_apply]
    exact hs _ _
  rw [hm,Matrix.rank_eq_finrank_range_toLin _ e.dualBasis e,Matrix.toLin_toMatrix]

/-- Pull back the full complex stress along a possibly rank-deficient list
of actual covectors. This matrix represents restriction to their true span,
even when the list has redundant members. -/
theorem ordinaryComplexMatrix_pull {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {k : ℕ} (e : Basis (Fin n) ℝ V) (b : Basis (Fin k) ℝ W) (L : W →ₗ[ℝ] V)
    (f g : LinearMap.BilinForm ℝ V) :
    let T := (LinearMap.toMatrix b e L).map (algebraMap ℝ ℂ)
    T.transpose * ordinaryComplexMatrix e f g * T = ordinaryComplexMatrix b (f.comp L L) (g.comp L L) := by
  let φ := algebraMap ℝ ℂ
  have single (F : LinearMap.BilinForm ℝ V) :
      ((LinearMap.toMatrix b e L).map φ).transpose * (LinearMap.BilinForm.toMatrix e F).map φ *
        (LinearMap.toMatrix b e L).map φ = (LinearMap.BilinForm.toMatrix b (F.comp L L)).map φ := by
    have he := congrArg (fun P : Matrix (Fin k) (Fin k) ℝ => P.map φ)
      (LinearMap.BilinForm.toMatrix_comp e b F L L)
    have ht : ((LinearMap.toMatrix b e L).map φ).transpose =
        (LinearMap.toMatrix b e L).transpose.map φ := rfl
    simpa only [Matrix.map_mul, ht] using he.symm
  rw [ordinaryComplexMatrix_decomposition e,ordinaryComplexMatrix_decomposition b]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [single f,single g]

end Coordinates

section MaterialForms

variable {E H M N D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  {p n : ℕ}

/-- One cotangent frame reads every ordinary first of the original tuple.
It depends on the material chart and the point only. -/
theorem ordinary_frame_at_source (c x : M) (hx : x ∈ (extChartAt I c).source)
    (b : Basis (Fin n) ℝ E) :
    ∃ e : Basis (Fin n) ℝ (StrongDual ℝ (TangentSpace I x)), ∀ g : M → ℝ,
      MDifferentiableAt I 𝓘(ℝ,ℝ) g x → ∀ j,
        e.equivFun (mvfderiv I g x) j = fderiv ℝ (g ∘ (extChartAt I c).symm) (extChartAt I c x) (b j) := by
  let f := extChartAt I c
  obtain ⟨L,hL⟩ := isInvertible_mfderiv_extChartAt hx
  let T := L.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x))
  have hT : (T : TangentSpace I x →L[ℝ] E) = mvfderiv I f x := by
    unfold mvfderiv
    rw [← hL]
    rfl
  let P := cotangentFrameCoordinates T b
  refine ⟨Module.Basis.ofEquivFun P,?_⟩
  intro g hg j
  rw [Module.Basis.equivFun_ofEquivFun]
  change mvfderiv I g x (T.symm (b j)) = _
  rw [mvfderiv_eq_chart_first hx hg,← hT]
  change fderiv ℝ (g ∘ f.symm) (f x) (T (T.symm (b j))) = _
  rw [T.apply_symm_apply]

/-- At the elected parameter every complex combination of two real
symmetric forms vanishing on the actual live squares has the required
rank in *any* material covector basis. No unit stress normalization enters
the statement. -/
theorem ReleasedComplexOrdinary.at_forms (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Basis (Fin n) ℝ E)
    (count : D → ℕ) (names : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ)
    (good : ReleasedComplexOrdinary A coords f₀ b count names t) (x : M) (d : D)
    (e : Basis (Fin n) ℝ (StrongDual ℝ (TangentSpace I x)))
    (F G : LinearMap.BilinForm ℝ (StrongDual ℝ (TangentSpace I x)))
    (hsF : ∀ u v, F u v = F v u) (hsG : ∀ u v, G u v = G v u)
    (hne : F ≠ 0 ∨ G ≠ 0)
    (rows : ∀ i, let α := mvfderiv I (affineGlobalField A f₀ (coords t) (names d i)) x
      F α α = 0 ∧ G α α = 0) :
    98*n/100 < (ordinaryComplexMatrix e F G).rank := by
  obtain ⟨c,hc,_⟩ := A.covers x
  obtain ⟨v,frame⟩ := ordinary_frame_at_source (I := I) (c : M) x hc b
  rw [← ordinaryComplexMatrix_rank_independent v e]
  refine good c _ ((extChartAt I (c : M)).map_source hc) d (ordinaryComplexMatrix v F G) ?_
    (ordinaryComplexMatrix_symm v F G hsF hsG) ?_
  · intro h
    obtain ⟨hz,hw⟩ := (ordinaryComplexMatrix_eq_zero_iff v F G).mp h
    exact hne.elim (fun ha => ha hz) (fun hb => hb hw)
  · intro i
    let g := affineGlobalField A f₀ (coords t) (names d i)
    have hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g := (hf _).add (finiteJetField_contMDiff A _ _)
    have hfirst : releasedMaterialFirsts A coords f₀ b (names d) c (t,extChartAt I (c : M) x) i =
        v.equivFun (mvfderiv I g x) := (funext (frame g (hg.mdifferentiableAt (by simp)))).symm
    rw [hfirst,ordinaryComplexSquare_zero]
    exact rows i
/-- The exact bad projection remaining on each conditioned basic chart.
The dimension in the cutoff is the rank of the basic columns actually
read there. Full stresses can have arbitrary ambient rank. -/
def releasedBasicBad (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ) (b : Basis (Fin n) ℝ E)
    {m l : ℕ} (live : Fin m ↪ N) (basic : Fin l ↪ N) (c : M) : Set (Fin p → ℝ) :=
  {t | ∃ y ∈ (extChartAt I c).target, ∃ P : Matrix (Fin n) (Fin n) ℂ, P ≠ 0 ∧ P.IsSymm ∧
    (∀ i, complexCoordinateSquare P (releasedMaterialFirsts A coords f₀ b live c (t,y) i) = 0) ∧
    let H₀ := Matrix.of (affineIndependentFirstMatrix A coords f₀ b basic c (t,y))
    let H₁ := H₀.map (algebraMap ℝ ℂ)
    (H₁.transpose*P*H₁).rank ≤ 9*H₀.rank/10}

/-- In a good basic chart the incidence rank is precisely that of the
bilinear table on the actual basic covectors, and the reference dimension
is their material span. This applies to a moving image without freezing its
dimension or replacing its basic map. -/
theorem releasedBasic_rank_at_source (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Basis (Fin n) ℝ E)
    {m l : ℕ} (live : Fin m ↪ N) (basic : Fin l ↪ N) (c x : M) (hx : x ∈ (extChartAt I c).source)
    (t : Fin p → ℝ) (good : t ∉ releasedBasicBad A coords f₀ b live basic c)
    (F G : LinearMap.BilinForm ℝ (StrongDual ℝ (TangentSpace I x)))
    (hsF : ∀ u v, F u v = F v u) (hsG : ∀ u v, G u v = G v u) (hne : F ≠ 0 ∨ G ≠ 0)
    (rows : ∀ i, let α := mvfderiv I (affineGlobalField A f₀ (coords t) (live i)) x
      F α α = 0 ∧ G α α = 0) :
    let u (i : Fin l) := mvfderiv I (affineGlobalField A f₀ (coords t) (basic i)) x
    let T := Matrix.of fun i j : Fin l => (⟨F (u i) (u j),G (u i) (u j)⟩ : ℂ)
    9*finrank ℝ (Submodule.span ℝ (Set.range u))/10 < T.rank := by
  intro u T
  let y := extChartAt I c x
  obtain ⟨e,frame⟩ := ordinary_frame_at_source c x hx b
  let P := ordinaryComplexMatrix e F G
  let H₀ := Matrix.of (affineIndependentFirstMatrix A coords f₀ b basic c (t,y))
  let H₁ := H₀.map (algebraMap ℝ ℂ)
  have hcol : H₀.col = e.equivFun ∘ u := by
    funext i a
    have hs := (hf (basic i)).add (finiteJetField_contMDiff A (coords t) (basic i))
    exact (frame _ (hs.mdifferentiableAt (by simp)) a).symm
  have hdim : H₀.rank = finrank ℝ (Submodule.span ℝ (Set.range u)) := by
    rw [Matrix.rank_eq_finrank_span_cols,hcol,Set.range_comp]
    change finrank ℝ (Submodule.span ℝ (e.equivFun.toLinearMap '' Set.range u)) =
      finrank ℝ (Submodule.span ℝ (Set.range u))
    rw [← Submodule.map_span e.equivFun.toLinearMap (Set.range u)]
    exact e.equivFun.finrank_map_eq (Submodule.span ℝ (Set.range u))
  let eb := Pi.basisFun ℝ (Fin l)
  let L := eb.constr ℝ u
  have hL (i) : L (eb i) = u i := eb.constr_basis ℝ u i
  have hmat : LinearMap.toMatrix eb e L = H₀ := by
    ext a i
    rw [LinearMap.toMatrix_apply,hL]
    exact (congrFun (congrFun hcol i) a).symm
  have hT : H₁.transpose * P * H₁ = T := by
    have eqn := ordinaryComplexMatrix_pull e eb L F G
    dsimp only at eqn
    rw [hmat] at eqn
    refine eqn.trans ?_
    ext i j
    change (⟨F (L (eb i)) (L (eb j)),G (L (eb i)) (L (eb j))⟩ : ℂ) = _
    rw [hL,hL] <;> rfl
  rw [← hdim,← hT]
  apply lt_of_not_ge
  intro hr
  apply good
  refine ⟨y,(extChartAt I c).map_source hx,P,?_,ordinaryComplexMatrix_symm e F G hsF hsG,?_,hr⟩
  · intro h
    obtain ⟨h₁,h₂⟩ := (ordinaryComplexMatrix_eq_zero_iff e F G).mp h
    exact hne.elim (fun z => z h₁) (fun z => z h₂)
  · intro i
    let g := affineGlobalField A f₀ (coords t) (live i)
    have hs := (hf (live i)).add (finiteJetField_contMDiff A (coords t) (live i))
    have hfirst : releasedMaterialFirsts A coords f₀ b live c (t,y) i = e.equivFun (mvfderiv I g x) :=
      (funext (frame g (hs.mdifferentiableAt (by simp)))).symm
    rw [hfirst]
    exact (ordinaryComplexSquare_zero e F G _).mpr (rows i)

end MaterialForms

section BasicRestriction

variable {n s k r p m : ℕ}

/-- In a basis adapted to a real basic image, put back *all* entries of
a full complex stress. The off-diagonal opposite block is the transpose
of the very same mixed entries. -/
def ordinaryBasicCompletion (A : Matrix (Fin s) (Fin s) ℂ) (w : BasicComplexExtras s k) :
    Matrix (Fin s ⊕ Fin k) (Fin s ⊕ Fin k) ℂ :=
  Matrix.fromBlocks A (Matrix.of w.1) (Matrix.of w.1).transpose (complexSymPivot w.2)

def ordinaryBasicExtrasOf (P : Matrix (Fin s ⊕ Fin k) (Fin s ⊕ Fin k) ℂ) (hP : P.IsSymm) :
    BasicComplexExtras s k :=
  ⟨P.submatrix Sum.inl Sum.inr, complexSymmetricEntries (P.submatrix Sum.inr Sum.inr) (hP.submatrix _)⟩

theorem ordinaryBasicCompletion_exact (P : Matrix (Fin s ⊕ Fin k) (Fin s ⊕ Fin k) ℂ) (hP : P.IsSymm) :
    ordinaryBasicCompletion (P.submatrix Sum.inl Sum.inl) (ordinaryBasicExtrasOf P hP) = P := by
  ext i j
  cases i with
  | inl i => cases j <;> rfl
  | inr i =>
    cases j with
    | inl j => exact hP.apply (.inr i) (.inl j)
    | inr j => rfl

/-- A nonzero restriction can be normalized on its own actual principal
rank chart. A zero restriction needs just the mixed and complementary
coordinates; the ambient stress may still be nonzero there. -/
theorem ordinaryBasicCompletion_covers (P : Matrix (Fin s ⊕ Fin k) (Fin s ⊕ Fin k) ℂ)
    (hP : P.IsSymm) :
    let A := P.submatrix Sum.inl Sum.inl
    (A = 0 ∧ ∃ w : BasicComplexExtras s k, ordinaryBasicCompletion 0 w = P) ∨
    ∃ (e : (Fin A.rank ⊕ Fin (s-A.rank)) ≃ Fin s) (j : Sym2 (Fin A.rank))
      (u : ComplexStressRankParameters j (s-A.rank)) (w : BasicComplexExtras s k)
      (z : ℂ), z ≠ 0 ∧ ordinaryBasicCompletion (complexStressRankChart e j u) w = z • P := by
  intro A
  by_cases hA : A = 0
  · left
    refine ⟨hA,ordinaryBasicExtrasOf P hP,?_⟩
    rw [← hA]
    exact ordinaryBasicCompletion_exact P hP
  · obtain ⟨e,j,u,z,hz,hchart⟩ := exists_complexStressRankChart A (hP.submatrix _) hA
    have sym : (z • P).IsSymm := by
      ext i j
      exact congrArg (fun c : ℂ => z*c) (hP.apply i j)
    right
    refine ⟨e,j,u,ordinaryBasicExtrasOf (z • P) sym,z,hz,?_⟩
    rw [hchart]
    exact ordinaryBasicCompletion_exact (z • P) sym

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A real normalized conditional chart costs one real ordinary equation
per live name. Moving the basic matrix and frame is allowed provided the
ordinary lifts leave the actual installed stress fixed at the mark. -/
theorem releasedOrdinary_basic_realChart_null (hn : realSliceDimensionThreshold ≤ n)
    (hinv : releasedOrdinaryInventory n m) (hmin : n/400 ≤ s) (hs : s ≤ n) (hr : r ≤ 9*s/10)
    (hdim : finrank ℝ X ≤ (n+1+n/20) + basicExtensionSlots n s + ((r+1).choose 2+r*(s-r)))
    (form : (Fin p → ℝ) × X → OrdinaryBilinearForm (Fin n → ℝ))
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (U Z : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (smooth : ContDiffOn ℝ ∞ form U) (jets : ContDiffOn ℝ ∞ jet U)
    (marked : ∀ z ∈ Z, z ∈ U ∧ form z ≠ 0 ∧ (∀ u v, form z u v = form z v u) ∧
      ∀ i, form z (jet z i) (jet z i) = 0)
    (lift : ∀ z ∈ Z, ∀ v : Fin m → Fin n → ℝ, ∃ t : Fin p → ℝ,
      fderiv ℝ form z (t,0) = 0 ∧ fderiv ℝ jet z (t,0) = v) :
    volume (Prod.fst '' Z) = 0 := by
  apply independentOrdinaryQuadrics_projection_null_of_fixed_form_lifts (Pi.basisFun ℝ (Fin n))
    form jet U hU smooth jets Z marked lift
  simpa using hdim.trans_lt (releasedOrdinary_basic_fee hn hinv le_rfl hmin hs hr)

/-- At a genuinely nonreal normalized conditional mark D supplies two
independent real square bills. Its real pencil reserve follows from the
already elected ordinary whole-rank exclusion on the same firsts. -/
theorem releasedOrdinary_basic_nonrealChart_null (hn : realSliceDimensionThreshold ≤ n)
    (hinv : releasedOrdinaryInventory n m) (hmin : n/400 ≤ s) (hs : s ≤ n) (hr : r ≤ 9*s/10)
    (hdim : finrank ℝ X ≤ (n+1+n/20) + 2*(basicExtensionSlots n s + ((r+1).choose 2+r*(s-r))))
    (form : (Fin p → ℝ) × X → ComplexRectBlock n n)
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (U Z : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (smooth : ContDiffOn ℝ ∞ form U) (jets : ContDiffOn ℝ ∞ jet U)
    (marked : ∀ z ∈ Z, z ∈ U ∧ (Matrix.of (form z)).IsSymm ∧ (∃ i j, form z i j = 1) ∧
      complexImagPartMap n (form z) ≠ 0 ∧ ∀ i, complexCoordinateSquare (form z) (jet z i) = 0)
    (whole : ∀ z ∈ Z, ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsSymm → A ≠ 0 →
      (∀ i, coordinateStress n A (jet z i) (jet z i) = 0) → 98*n/100 < A.rank)
    (lift : ∀ z ∈ Z, ∀ v : Fin m → Fin n → ℝ, ∃ t : Fin p → ℝ,
      fderiv ℝ jet z (t,0) = v ∧ fderiv ℝ form z (t,0) = 0) :
    volume (Prod.fst '' Z) = 0 := by
  have hN := (fixedDimensionThreshold_covers (realSlice_fixed hn)).1
  have fee := releasedOrdinary_basic_fee hn hinv le_rfl hmin hs hr
  apply complexOrdinaryPair_projection_null form jet U hU smooth jets Z _ lift (by omega)
  intro z hz
  obtain ⟨hu,hsym,⟨a,b,hab⟩,him,zero⟩ := marked z hz
  refine ⟨hu,hsym,complexWitness_realPencil_reserve (form z) hsym a b hab him (jet z) zero ?_,zero⟩
  intro P hP hne hzero
  have bound : 98*n/100 < (Matrix.of P).rank := whole z hz P hP hne hzero
  omega

end BasicRestriction

section Installed

variable {E H M N D S F Y : Type*} {n p : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- All genuinely measured held squares annihilate the two original
coefficient vectors. Thus the complexified *held* kernel gets its rank
before taking the kernel of the residual measurement. -/
theorem ReleasedComplexOrdinary.held_rank (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b₀ : Basis (Fin n) ℝ E)
    (count : D → ℕ) (names : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ)
    (good : ReleasedComplexOrdinary A coords f₀ b₀ count names t) (x : M) (d : D)
    (b e : Basis (Fin n) ℝ (StrongDual ℝ (TangentSpace I x)))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (hrow : ∀ i, IsMeasuredSquare b B (mvfderiv I (affineGlobalField A f₀ (coords t) (names d i)) x))
    (u v : B.ker) (huv : u ≠ 0 ∨ v ≠ 0) :
    98*n/100 < (ordinaryComplexMatrix e (pencilStressReading b u.val) (pencilStressReading b v.val)).rank := by
  have hz (q : B.ker) (hq : q ≠ 0) : pencilStressReading b q.val ≠ 0 := by
    intro h
    exact hq (Subtype.ext ((pencilStressReading_injective b) (h.trans (map_zero _).symm)))
  apply good.at_forms A coords f₀ hf b₀ count names t x d e _ _
    (fun a k => materialStress_symm u.val _ _) (fun a k => materialStress_symm v.val _ _)
    (huv.imp (hz u) (hz v))
  exact fun i => ⟨(hrow i).vanishes u,(hrow i).vanishes v⟩

/-- Read the physical bilinear form through the installed full operator.
The kernel vector, residual coordinates and held square slots are those
of the original stack. The rank applies in finite dimension without
normalizing either the stress or the target metric. -/
theorem InstalledPencilRows.wholeRank_of_released (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b₀ : Basis (Fin n) ℝ E)
    (count : D → ℕ) (names : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ)
    (good : ReleasedComplexOrdinary A coords f₀ b₀ count names t) (x : M) (d : D)
    {b : Basis (Fin n) ℝ (StrongDual ℝ E)}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {j : S ≃ₗ[ℝ] SymmetricSquare E} {C : S →L[ℝ] F}
    {R : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows (X := E) j C b B R)
    (hrow : ∀ i, IsMeasuredSquare b B (mvfderiv I (affineGlobalField A f₀ (coords t) (names d i)) x))
    (q : C.ker) (hq : q ≠ 0) :
    97*n/100 ≤ finrank ℝ (physicalStressBilinear (X := E) j C q).range := by
  let u := (a.kernelEquiv q).val
  have hu : u ≠ 0 := by
    intro he
    have hq' : a.kernelEquiv q = 0 := Subtype.ext he
    exact hq (a.kernelEquiv.map_eq_zero_iff.mp hq')
  have h := good.held_rank A coords f₀ hf b₀ count names t x d b b B hrow u 0 (Or.inl hu)
  change 98*n/100 < (ordinaryComplexMatrix b (pencilStressReading b (a.source q.val))
    (pencilStressReading b 0)).rank at h
  rw [map_zero,ordinaryComplexMatrix_realRank b _ (fun v w => materialStress_symm (a.source q.val) _ _)] at h
  rw [a.form]
  exact complex_rank_cutoff_buffer h

/-- The only second-rank hypothesis of the signed-group consumer is
the genuine two-direction held-kernel estimate. -/
theorem InstalledPencilRows.groupBounds_of_released (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b₀ : Basis (Fin n) ℝ E)
    (count : D → ℕ) (names : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ)
    (good : ReleasedComplexOrdinary A coords f₀ b₀ count names t) (x : M) (d : D)
    {b : Basis (Fin n) ℝ (StrongDual ℝ E)}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {j : S ≃ₗ[ℝ] SymmetricSquare E} {C : S →L[ℝ] F}
    {R : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows (X := E) j C b B R)
    (hrow : ∀ i, IsMeasuredSquare b B (mvfderiv I (affineGlobalField A f₀ (coords t) (names d i)) x))
    (htwo : ∀ u v, LinearIndependent ℝ ![u,v] →
      finrank ℝ (coefficientDoubleKernel b B u v) ≤ 13603*ceilSqrt n) : InstalledGroupRankBounds a :=
  ⟨a.wholeRank_of_released A coords f₀ hf b₀ count names t good x d hrow, htwo⟩

/-- The original ordinary scalar and its measured solution agree on the
whole manifold for each unassigned live name. Consequently their material
firsts agree, including in a frame depending on the complete installed
operator. The same square slots are used throughout the rank transport. -/
theorem InstalledPencilRows.groupBounds_of_measuredReleased {Site Color : Type*} [Fintype Site]
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b₀ : Basis (Fin n) ℝ E)
    (count : D → ℕ) (names : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ)
    (good : ReleasedComplexOrdinary A coords f₀ b₀ count names t) (x : M) (d : D)
    (L : MeasuringLayout Site Color N) (η : Site → M → ℝ) (Φ : M → N → ℝ) (ε : ℝ)
    (solve : ∀ y, couplingOperator (L.operator η) (ε,y) (Φ y) = fun i => affineGlobalField A f₀ (coords t) i y)
    (live : ∀ i, L.slot (names d i) = none)
    {b : Basis (Fin n) ℝ (StrongDual ℝ E)}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {j : S ≃ₗ[ℝ] SymmetricSquare E} {C : S →L[ℝ] F}
    {R : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows (X := E) j C b B R)
    (rows : ∀ i, IsMeasuredSquare b B (mvfderiv I (fun y => Φ y (names d i)) x))
    (two : ∀ u v, LinearIndependent ℝ ![u,v] →
      finrank ℝ (coefficientDoubleKernel b B u v) ≤ 13603*ceilSqrt n) : InstalledGroupRankBounds a := by
  apply a.groupBounds_of_released A coords f₀ hf b₀ count names t good x d _ two
  intro i
  have he : (fun y => Φ y (names d i)) = affineGlobalField A f₀ (coords t) (names d i) := by
    funext y
    exact L.solved_unassigned_row η _ (Φ y) ε y (solve y) (names d i) (live i)
  rw [← he]
  exact rows i


end Installed

end CriticalEmbedding.Endpoint


namespace CriticalEmbedding.Endpoint

open Set MeasureTheory Matrix Module Manifold Bundle Coefficients Coefficients.Continuation Incidence
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open scoped BigOperators Classical ContDiff Topology AtlasParameterInstances TensorProduct

universe u v

/-- The arguments of all these existence and quantitative bounds are
absolute. The sparse projection uses the funded *total* of 6000000000
and the affine whole-form projection uses 7000022+13603 in the released
inventory. Neither numerical parameter is a number of chart centers. -/
def absoluteEndpointThreshold : ℕ :=
  max (max releasedOrdinaryThreshold (basicRestrictionThreshold 7013625))
    (max (max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose)
      FundedInventory.exists_released_layout.choose)

theorem absoluteEndpointThreshold_released {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    releasedOrdinaryThreshold ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)

theorem absoluteEndpointThreshold_sparse {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n :=
  (le_max_left _ _).trans ((le_max_right _ _).trans hn)

theorem absoluteEndpointThreshold_basic {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    basicRestrictionThreshold 7013625 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)

theorem absoluteEndpointThreshold_layout {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    FundedInventory.exists_released_layout.choose ≤ n :=
  (le_max_right _ _).trans ((le_max_right _ _).trans hn)

theorem absoluteEndpointThreshold_realSlice {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    realSliceDimensionThreshold ≤ n := (le_max_left _ _).trans (absoluteEndpointThreshold_released hn)

theorem absoluteEndpointThreshold_source {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    2^40 ≤ n := (fixedDimensionThreshold_covers (realSlice_fixed (absoluteEndpointThreshold_realSlice hn))).1

/-- The admissible dimensions have a true target coordinate, before any
choice of an origin or a separating component translation. -/
theorem absoluteEndpointThreshold_coordinate {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    0 < criticalDim n := by
  have hlarge := absoluteEndpointThreshold_source hn
  have hsplit := (realSlice_numerics (absoluteEndpointThreshold_realSlice hn)).reference.1
  omega

/-- A budget for every admissible color, register width, signed group
count and released basic image. It can be used before fixing the
complex witness rank, marked-space dimension or corank loss. -/
structure EndpointDimensionData (n : ℕ) : Prop where
  source : 2^40 ≤ n
  exactTarget : (2*n-1)+verticalSlotCount n = criticalDim n
  targetCoordinate : 0 < criticalDim n
  legacy : FixedDimensionNumerics n
  slice : AbsoluteDimensionNumerics n 13603
  sparse : max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n
  movingBasic : basicRestrictionThreshold 7013625 ≤ n
  whole : absoluteComplexRankThreshold 7013625 ≤ n
  projector : SignedPencilScratch.pencilTestDim 96 n + 1 ≤ n/9 ∧ n/9 ≤ n/8
  group : ∀ J d, J ≤ 13603*ceilSqrt n → d+96*96+1 = n/9 →
    SignedGroupDimensionBounds n J ∧
    96*installedGroupCount n+n < d+(97*n)/100 ∧
    2*installedGroupCount n+J < d ∧ 2*n+n/20 < 3916*installedGroupCount n
  basic : ∀ m h s r, releasedOrdinaryInventory n m → h ≤ n+1+n/20 → n/400 ≤ s → s ≤ n → r ≤ 9*s/10 →
    h + basicExtensionSlots n s + ((r+1).choose 2+r*(s-r)) < m
  isolates : ∀ m, 2*n*(Nat.sqrt n+1) ≤ m+35*(Nat.sqrt n+1) →
    ∀ r ≤ Nat.sqrt n+3, n + ((r+1).choose 2 - 1 + r*(n-r)) < m

theorem absoluteEndpointDimensionData {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    EndpointDimensionData n := by
  let slice := absoluteEndpointThreshold_realSlice hn
  have large := absoluteEndpointThreshold_source hn
  have fixed := realSlice_fixed slice
  have test := fixed_pencil_obstruction fixed
  exact ⟨large,(realSlice_numerics slice).reference.1,absoluteEndpointThreshold_coordinate hn,
    fixedDimensionNumerics fixed,realSlice_numerics slice,absoluteEndpointThreshold_sparse hn,absoluteEndpointThreshold_basic hn,
    (le_max_right _ _).trans (absoluteEndpointThreshold_released hn),⟨test.1,test.2.1⟩,
    fun _ _ hj hd => realSlice_signedGroup_fees slice hj hd,
    fun _ _ _ _ hm hh hmin hs hr => releasedOrdinary_basic_fee slice hm hh hmin hs hr,
    fun _ hm => complexIsolateReserve_fee (C := 35) (by omega) hm⟩

/-- Elect the actual funded position table before any deletion patterns,
and retain its original slot identifiers when producing the released lists. -/
theorem absoluteEndpoint_released_layout {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    let positive : 0 < n := (realSlice_numerics (absoluteEndpointThreshold_realSlice hn)).positive
    ∃ (k : ℕ) (pos : Fin ((n-1).choose 2) ≃ FundedInventory.FullPositions n positive (Fin k)),
      (n+1).choose 2 ≤ (FundedInventory.ordinarySlots pos).card + 7000022*n*(Nat.sqrt n+1) ∧
      ∀ erased : Finset (Fin ((n-1).choose 2)), erased.card ≤ 13603*n*(Nat.sqrt n+1) →
        releasedOrdinaryInventory n (releasedOrdinaryAtoms pos erased).card := by
  intro hpos
  obtain ⟨k,pos,hc⟩ := FundedInventory.exists_released_layout.choose_spec n
    (absoluteEndpointThreshold_layout hn) hpos
  refine ⟨k,pos,hc,?_⟩
  intro erased he
  exact releasedOrdinaryAtoms_inventory (D := Unit) rfl pos (fun _ => erased) (fun _ => he) ()

section Basic

variable {E H M N D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  {p n : ℕ}

/-- On one raw material tuple the released ordinary family has its absolute
rank and its lower rank on the actual basic image. The stored complement
is the projection defined by the chart-to-cotangent transport. -/
structure ReleasedBasicMaterial (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (b : Basis (Fin n) ℝ E) (basic : Fin (n/20) ↪ N)
    (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ) : Prop where
  whole : ReleasedComplexOrdinary A coords f₀ b count live t
  image : ∀ (c : A.centers) (x : E), x ∈ (extChartAt I c.val).target →
    let P := Matrix.of (affineIndependentFirstMatrix A coords f₀ b basic c.val (t,x))
    P.rank = n/20 ∨ P.rank = n/20-1
  relative : ∀ (c : A.centers) (d : D), t ∉ releasedBasicBad A coords f₀ b (live d) basic (c : M)

/-- Use the strict whole and moving-image estimates from the same joint
basic-ordinary jet projection. In particular the exceptional sets require
no separate choice of the basic matrix or of its rank stratum. -/
theorem ae_absoluteEndpoint_releasedBasic [Countable D]
    (hn : absoluteEndpointThreshold ≤ n) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Basis (Fin n) ℝ E)
    (basic : Fin (n/20) ↪ N) (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (hdis : ∀ d, Disjoint (range basic) (range (live d)))
    (hinv : ∀ d, releasedOrdinaryInventory n (count d)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ReleasedBasicMaterial A coords f₀ b basic count live t := by
  have hd : finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  filter_upwards [ae_affineBasicRestrictionRank (C := 7013625) A coords f₀ hf b hd basic count live hdis
    (absoluteEndpointThreshold_basic hn) hinv] with t ht
  refine ⟨?_,fun c x hx => (ht c x hx).1,?_⟩
  · intro c x hx d Q hQ hs hzero
    have rank := ((ht c x hx).2 d Q hQ hs hzero).1
    omega
  · rintro c d ⟨x,hx,Q,hQ,hs,hzero,low⟩
    have rank := ((ht c x hx).2 d Q hQ hs hzero).2
    let P := Matrix.of (affineIndependentFirstMatrix A coords f₀ b basic c.val (t,x))
    change (basicStressRestriction (P.map (algebraMap ℝ ℂ)) Q).rank ≤ 9*P.rank/10 at low
    change 9*P.rank < 10*(basicStressRestriction (P.map (algebraMap ℝ ℂ)) Q).rank at rank
    omega

theorem disjoint_releasedAtomNames {V : Type*} [Fintype V] {k : ℕ}
    (basic : Fin k ↪ N) (raw : V ↪ N) (s : Finset V) (hd : Disjoint (range basic) (range raw)) :
    Disjoint (range basic) (range (releasedAtomNames raw s)) := by
  apply Set.disjoint_left.mpr
  rintro y hy ⟨i,rfl⟩
  exact (Set.disjoint_left.mp hd) hy ⟨_,rfl⟩

/-- Both quantitative ranks refer to one unnormalized pair of physical
forms at the same point. Ordinary rows come from the released list and
the smaller matrix is the table on the actual basic cotangent vectors. -/
theorem ReleasedBasicMaterial.ranks_at_source (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Basis (Fin n) ℝ E)
    (basic : Fin (n/20) ↪ N) (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ)
    (good : ReleasedBasicMaterial A coords f₀ b basic count live t) (x : M) (d : D)
    (e : Basis (Fin n) ℝ (StrongDual ℝ (TangentSpace I x)))
    (F G : LinearMap.BilinForm ℝ (StrongDual ℝ (TangentSpace I x)))
    (hF : ∀ i j, F i j = F j i) (hG : ∀ i j, G i j = G j i) (nz : F ≠ 0 ∨ G ≠ 0)
    (rows : ∀ i, let z := mvfderiv I (affineGlobalField A f₀ (coords t) (live d i)) x
      F z z = 0 ∧ G z z = 0) :
    let u := fun i => mvfderiv I (affineGlobalField A f₀ (coords t) (basic i)) x
    let T := Matrix.of fun i j => (⟨F (u i) (u j),G (u i) (u j)⟩ : ℂ)
    98*n/100 < (ordinaryComplexMatrix e F G).rank ∧
      9*finrank ℝ (Submodule.span ℝ (range u))/10 < T.rank := by
  obtain ⟨c,hc,_⟩ := A.covers x
  exact ⟨good.whole.at_forms A coords f₀ hf b count live t x d e F G hF hG nz rows,
    releasedBasic_rank_at_source A coords f₀ hf b (live d) basic c x hc t (good.relative c d) F G hF hG nz rows⟩

end Basic

section Reserve

open Coefficients.ComplexPrefix

/-- The full released inventory can fund the rounded reserve on the
ordinary scalar family itself, even with the larger real-slice bill. -/
theorem absoluteEndpoint_reserve_fits {n m : ℕ} (hn : absoluteEndpointThreshold ≤ n)
    (hm : releasedOrdinaryInventory n m) : 2*n*(Nat.sqrt n+1) ≤ m := by
  have positive := (realSlice_numerics (absoluteEndpointThreshold_realSlice hn)).positive
  have root := realSlice_released_root (absoluteEndpointThreshold_realSlice hn)
  have slack : 2*(7013625+2)*(Nat.sqrt n+1) ≤ n := by omega
  have paid := Nat.mul_le_mul_left n slack
  have two : (n+1)*n ≤ 2*((n+1).choose 2)+1 := by
    rw [Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
    omega
  unfold releasedOrdinaryInventory at hm
  nlinarith only [two,hm,paid,positive]

/-- Select genuine unrelated atoms in the funded layout before any
physical row is marked. Their position identifiers remain available to
measure the intersection with the changed positions. -/
theorem absoluteEndpoint_choose_isolates {n q : ℕ} {Ordinary : Type*} [Fintype Ordinary]
    (hn : absoluteEndpointThreshold ≤ n) (pos : Fin q ≃ FundedInventory.FullPositions n
      (realSlice_numerics (absoluteEndpointThreshold_realSlice hn)).positive Ordinary)
    (hq : q = (n-1).choose 2) : Nonempty (Fin (2*n*(Nat.sqrt n+1)) ↪ Ordinary) := by
  have hm := releasedOrdinaryAtoms_inventory (D := Unit) hq pos (fun _ => ∅) (by simp) ()
  have enough := absoluteEndpoint_reserve_fits hn hm
  simp [releasedOrdinaryAtoms] at enough
  let e := Fintype.equivFin Ordinary
  let sub : Fin (2*n*(Nat.sqrt n+1)) ↪ Fin (Fintype.card Ordinary) :=
    ⟨fun i => ⟨i.val,i.isLt.trans_le enough⟩,fun i j hij => Fin.ext (congrArg (fun z : Fin (Fintype.card Ordinary) ↦ z.val) hij)⟩
  exact ⟨sub.trans e.symm.toEmbedding⟩

variable {E H M N Ordinary : Type*} [Fintype N] [Fintype Ordinary]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {n p q : ℕ}

/-- All allowed changes are read at one mark in the initially reserved
ordinary coordinates. The scalar names are those of the funded layout. -/
def EndpointIsolateReserve
    {hn : 0 < n} (pos : Fin q ≃ FundedInventory.FullPositions n hn Ordinary)
    (raw : Ordinary ↪ N) (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ Ordinary)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (b : Basis (Fin n) ℝ E) (t : Fin p → ℝ) : Prop :=
  let damaged := fun (u : Finset (Fin q)) => Finset.univ.filter (fun i => FundedInventory.ordinarySlot pos (keep i) ∈ u)
  let alive := fun (u : Finset (Fin q)) => Finset.univ \ damaged u
  ∀ (c : A.centers) (u : Finset (Fin q)), (damaged u).card ≤ 35*(Nat.sqrt n+1) →
    ∀ x ∈ (extChartAt I (c : M)).target, Reserve (Nat.sqrt n+1) (fun i =>
      (affineMaterialReadings A coords f₀ b c (t,x) (releasedAtomNames (keep.trans raw) (alive u) i)).2)

/-- Intersect the actual deleted positions with the prechosen reserve.
A large deletion elsewhere in the funded graph does not spend any of
these names. All allowed deletions are tested at the same affine tuple. -/
theorem ae_absoluteEndpoint_prefixReserve
    (hn : absoluteEndpointThreshold ≤ n) (pos : Fin q ≃ FundedInventory.FullPositions n
      (realSlice_numerics (absoluteEndpointThreshold_realSlice hn)).positive Ordinary)
    (raw : Ordinary ↪ N) (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ Ordinary)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Basis (Fin n) ℝ E) :
    let damaged := fun (u : Finset (Fin q)) => Finset.univ.filter (fun i => FundedInventory.ordinarySlot pos (keep i) ∈ u)
    let alive := fun (u : Finset (Fin q)) => Finset.univ \ damaged u
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (c : A.centers) (u : Finset (Fin q)),
      (damaged u).card ≤ 35*(Nat.sqrt n+1) → ∀ x ∈ (extChartAt I (c : M)).target,
        Reserve (Nat.sqrt n+1) (fun i => (affineMaterialReadings A coords f₀ b c (t,x)
          (releasedAtomNames (keep.trans raw) (alive u) i)).2) := by
  intro damaged alive
  let Menu := {u : Finset (Fin q) // (damaged u).card ≤ 35*(Nat.sqrt n+1)}
  let count := fun u : Menu => (alive u.val).card
  let names := fun u : Menu => releasedAtomNames (keep.trans raw) (alive u.val)
  have paid (u : Menu) : 2*n*(Nat.sqrt n+1) ≤ count u+35*(Nat.sqrt n+1) := by
    have h : (Finset.univ : Finset (Fin (2*n*(Nat.sqrt n+1)))).card ≤
        (alive u.val).card+(damaged u.val).card := Finset.card_le_card_sdiff_add_card
    simpa only [Finset.card_univ,Fintype.card_fin] using h.trans (Nat.add_le_add_left u.property _)
  have large := absoluteEndpointThreshold_source hn
  filter_upwards [ae_affine_isolate_reserve (C := 35) A coords f₀ hf b count names (by omega) paid] with t ht
  exact fun c u hu => ht c ⟨u,hu⟩

section PhysicalGraph

open Incidence.MasterGroup Incidence.FundedGraph Incidence.FundedInventory Incidence.FundedBaseline
open Incidence.OldClassification Incidence.OldRows Incidence.SharpBaseline Incidence.BaselineBlocks

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

/-- The large prefix reserve can use the very same 6000000000 menu as
the short-support election. Count only one diagonal per reserved atom.
Keeping the entire neighborhood at each reserved atom would introduce
an extra square-root factor. The ordinary and special labels are
disjoint in the original physical vertex indexing. -/
theorem absoluteEndpoint_physicalReserveMenu {n v : ℕ} {Ord : Type*} [Fintype Ord]
    (hn : absoluteEndpointThreshold ≤ n) (e : Fin v ≃ PhysicalVertices n Ord)
    (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ Ord) (base : Fin v → Finset (Fin v))
    (hbase : ∀ i, (base i).card ≤ extendedDegree (oldDegree n)+1) :
    let split : Fin v ≃ Ord ⊕ PhysicalVertices n Empty := e.trans splitOrdinary
    let right : PhysicalVertices n Empty ↪ Fin v := Function.Embedding.inr.trans split.symm.toEmbedding
    let left : Fin (2*n*(Nat.sqrt n+1)) ↪ Fin v :=
      (keep.trans Function.Embedding.inl).trans split.symm.toEmbedding
    let special := Finset.univ.map right
    let reserved := Finset.univ.map left
    ∃ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
      (∀ i ∈ special, g.val i = base i) ∧ (∀ i ∈ reserved, g.val i = {i}) ∧
      (∀ i, i ∉ special → i ∉ reserved → g.val i = ∅) ∧
      (∑ i, (g.val i).card) ≤ 5922000002*n*(Nat.sqrt n+1) := by
  intro split right left special reserved
  let graph := includeIsolatedDiagonals (trim base special) reserved
  have hdis (i : Fin v) (hi : i ∈ reserved) : i ∉ special := by
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hi
    rintro h
    obtain ⟨k,_,hk⟩ := Finset.mem_map.mp h
    have impossible := congrArg split (hk.trans hj.symm)
    change split (split.symm (Sum.inr k)) = split (split.symm (Sum.inl (keep j))) at impossible
    simp at impossible
  have onOld (i : Fin v) (hi : i ∈ special) : graph i = base i := by
    have hout : i ∉ reserved := fun hr => hdis i hr hi
    simp [graph,includeIsolatedDiagonals,trim,hi,hout]
  have onReserve (i : Fin v) (hi : i ∈ reserved) : graph i = {i} := by
    simp [graph,includeIsolatedDiagonals,trim,hi,hdis i hi]
  have away (i : Fin v) (hi : i ∉ special) (hr : i ∉ reserved) : graph i = ∅ := by
    simp [graph,includeIsolatedDiagonals,trim,hi,hr]
  have degree (i : Fin v) : (graph i).card ≤ extendedDegree (oldDegree n)+1 := by
    by_cases hs : i ∈ special
    · rw [onOld i hs]
      exact hbase i
    · by_cases hr : i ∈ reserved
      · rw [onReserve i hr,Finset.card_singleton]
        omega
      · simp [away i hs hr]
  have large := absoluteEndpointThreshold_source hn
  have hd := closed_star_846 (n := n) (by omega)
  have hs : special.card ≤ 7000000*n := by
    dsimp only [special]
    rw [Finset.card_map,Finset.card_univ]
    exact special_card_le (n := n) (by omega)
  have hr : reserved.card = 2*n*(Nat.sqrt n+1) := by simp [reserved]
  have cost := (trim_sum base special (846*(Nat.sqrt n+1)) (fun i => (hbase i).trans hd)).trans
    (Nat.mul_le_mul_right _ hs)
  have summed : (∑ i, (graph i).card) ≤ 5922000002*n*(Nat.sqrt n+1) := by
    apply (includeIsolatedDiagonals_bill (trim base special) reserved).2.trans
    calc
      _ ≤ (7000000*n)*(846*(Nat.sqrt n+1)) + reserved.card := Nat.add_le_add_right cost _
      _ = 5922000002*n*(Nat.sqrt n+1) := by rw [hr]; ring
  have big : (∑ i, (graph i).card) ≤ 6000000000*n*(Nat.sqrt n+1) :=
    summed.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
  exact ⟨⟨graph,degree,big⟩,onOld,onReserve,away,summed⟩

end PhysicalGraph

end Reserve

section Election

variable {O U A L B R J N E H M : Type*}
  [Fintype O] [Fintype U] [Fintype A] [Fintype L] [Fintype B] [Fintype R] [Fintype J] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {n v h d p q Δ : ℕ}

/-- The full real and every plane-restricted complex test use the same
numerical registers and the chart readings of the same raw material field. -/
def EndpointSparseMaterial (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N) (f₀ : N → M → ℝ)
    (b : Basis (Fin n) ℝ E) (inputs : RegisteredInputs L R U J ↪ N)
    (ord : Fin v ≃ RegisteredNames O A B J) (Δ : ℕ) (w : JointNumberSpace O U A L B R)
    (t : Fin p → ℝ) : Prop :=
  ∀ (c : atlas.centers) (x : E), x ∈ (extChartAt I (c : M)).target →
    let α := affineRestrictedElementaryReadings atlas f₀ b inputs (Equiv.refl (Fin n)).toEmbedding (c : M) (coords t,x)
    ∀ graph : SparseStarMenu n v 6000000000 Δ,
      realTwoComplexSixteen graph.val (realSparseMaterialColumns ord w α)

/-- The raw material window and extra conull requirements may depend on
the elected registers. Whole-form rank, relative basic rank, joint firsts,
inertia and the full sparse tests all use this one scalar tuple. -/
theorem elect_absoluteEndpoint_material {Deletion Sign Site : Type*} [Countable Deletion] [Countable Sign]
    (hn : absoluteEndpointThreshold ≤ n)
    (jointCells : FullJointCells O U A L B R J n ≃ Fin q) (idx : RegisteredInputs L R U J × Fin n ≃ Fin d)
    (ord : Fin v ≃ RegisteredNames O A B J) (o : Fin (selectedRegisterWidth n) ↪ U)
    (la : Fin (selectedRegisterWidth n) ↪ L) (ra : Fin (selectedRegisterWidth n) ↪ R)
    (degree : Δ ≤ 846*(Nat.sqrt n+1))
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (num : (Fin h → ℝ) ≃L[ℝ] JointNumberSpace O U A L B R)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Basis (Fin n) ℝ E)
    (inputs : RegisteredInputs L R U J ↪ N) (V : Set (JointNumberSpace O U A L B R)) (hV : IsOpen V) (hne : V.Nonempty)
    (joint : Fin (2*(n/2)) ↪ N) (basic : Fin (n/20) ↪ N) (color : Fin (2*(n/2)) → Bool)
    (sold : Sign → ℕ) (signNames : ∀ z, Fin (sold z) ↪ N) (active : Sign → Finset Site)
    (name : Site → Finset (Fin (2*(n/2)))) (siteColor : Site → Fin (fundedColors n))
    (hc : ∀ z, Set.InjOn siteColor (↑(active z) : Set Site))
    (hi : ∀ z, verticalSlotCount n ≤ sold z + inertiaBatchSlots n + 13603*(n*ceilSqrt n))
    (hs : ∀ z a, a ∈ (active z).image name → a.card ≤ 2)
    {Ordinary : Type*} [Fintype Ordinary]
    (pos : Fin ((n-1).choose 2) ≃ FundedInventory.FullPositions n (realSlice_numerics (absoluteEndpointThreshold_realSlice hn)).positive Ordinary)
    (raw : Ordinary ↪ N) (hdis : Disjoint (range basic) (range raw))
    (erased : Deletion → Finset (Fin ((n-1).choose 2))) (he : ∀ z, (erased z).card ≤ 13603*n*(Nat.sqrt n+1))
    (extra : JointNumberSpace O U A L B R → (Fin p → ℝ) → Prop)
    (hextra : ∀ w ∈ V, smallNumericalRegisters (J := J) (10000*(Δ+1)) w →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), extra w t)
    (window : JointNumberSpace O U A L B R → Set (FiniteJetParameters atlas N))
    (opened : ∀ w ∈ V, IsOpen (window w)) (feasible : ∀ w ∈ V, (window w).Nonempty) :
    let atoms := fun z => releasedOrdinaryAtoms pos (erased z)
    let count := fun z => (atoms z).card
    let live := fun z => releasedAtomNames raw (atoms z)
    ∃ keep : Fin (2*n*(Nat.sqrt n+1)) ↪ Ordinary, ∃ w ∈ V, smallNumericalRegisters (J := J) (10000*(Δ+1)) w ∧
      ∃ t, coords t ∈ window w ∧ extra w t ∧ EndpointSparseMaterial atlas coords f₀ b inputs ord Δ w t ∧
        EndpointIsolateReserve pos raw keep atlas coords f₀ b t ∧
        ReleasedBasicMaterial atlas coords f₀ b basic count live t ∧
        MaterialRankInertia I (affineGlobalField atlas f₀ (coords t)) joint basic color sold signNames active name := by
  intro atoms count live
  have hd : finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have degree' : Δ ≤ 6000000000*(Nat.sqrt n+1) :=
    degree.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨keep⟩ := absoluteEndpoint_choose_isolates hn pos rfl
  have reserve : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), EndpointIsolateReserve pos raw keep atlas coords f₀ b t :=
    ae_absoluteEndpoint_prefixReserve hn pos raw keep atlas coords f₀ hf b
  obtain ⟨w,hw,hreg,hsparse⟩ := electCommonSparseSupportMenu 6000000000 (absoluteEndpointThreshold_sparse hn)
    jointCells idx ord o la ra Δ degree' atlas coords num f₀ hf b inputs V hV hne
  have rel := ae_absoluteEndpoint_releasedBasic hn atlas coords f₀ hf b basic count live
    (fun z => disjoint_releasedAtomNames basic raw (atoms z) hdis) (releasedOrdinaryAtoms_inventory rfl pos erased he)
  have sign := ae_realSliceRankInertia (absoluteEndpointThreshold_realSlice hn) atlas coords f₀ hf b hd
    joint basic color sold signNames active name siteColor hc hi hs
  obtain ⟨u,hu⟩ := feasible w hw
  have hop := (opened w hw).preimage coords.continuous
  have hnon : (coords ⁻¹' window w).Nonempty := ⟨coords.symm u,by simpa using hu⟩
  exact ⟨keep,w,hw,hreg,((frequently_ae_mem_iff.mpr (hop.measure_pos volume hnon).ne').and_eventually
    ((hextra w hw hreg).and (hsparse.and (reserve.and (rel.and sign))))).exists⟩

end Election

section Installed

variable {E H M N D S F Y : Type*} {p n : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The measured installation inherits both estimates for every nonzero
pair of held stresses. The third output uses the physical basic rows of
the initially elected field, as in the moving-image projection. -/
theorem ReleasedBasicMaterial.installed_measured {Site Color : Type*} [Fintype Site]
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b₀ : Basis (Fin n) ℝ E)
    (basic : Fin (n/20) ↪ N) (count : D → ℕ) (names : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ)
    (good : ReleasedBasicMaterial A coords f₀ b₀ basic count names t) (x : M) (d : D)
    (L : MeasuringLayout Site Color N) (η : Site → M → ℝ) (Φ : M → N → ℝ) (ε : ℝ)
    (solve : ∀ y, couplingOperator (L.operator η) (ε,y) (Φ y) = fun i => affineGlobalField A f₀ (coords t) i y)
    (live : ∀ i, L.slot (names d i) = none)
    {b : Basis (Fin n) ℝ (StrongDual ℝ E)}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {j : S ≃ₗ[ℝ] SymmetricSquare E} {C : S →L[ℝ] F}
    {R : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows (X:=E) j C b B R)
    (rows : ∀ i, IsMeasuredSquare b B (mvfderiv I (fun y => Φ y (names d i)) x))
    (two : ∀ u v, LinearIndependent ℝ ![u,v] →
      finrank ℝ (coefficientDoubleKernel b B u v) ≤ 13603*ceilSqrt n) :
    InstalledGroupRankBounds a ∧
    ∀ (u v : B.ker), u ≠ 0 ∨ v ≠ 0 →
      let f := pencilStressReading b u.val
      let g := pencilStressReading b v.val
      let α := fun i => mvfderiv I (affineGlobalField A f₀ (coords t) (basic i)) x
      let T := Matrix.of fun i k => (⟨f (α i) (α k),g (α i) (α k)⟩ : ℂ)
      98*n/100 < (ordinaryComplexMatrix b f g).rank ∧
        9*finrank ℝ (Submodule.span ℝ (range α))/10 < T.rank := by
  have hraw (i : Fin (count d)) : IsMeasuredSquare b B (mvfderiv I (affineGlobalField A f₀ (coords t) (names d i)) x) := by
    have eqn : (fun y => Φ y (names d i)) = affineGlobalField A f₀ (coords t) (names d i) := by
      funext y
      exact L.solved_unassigned_row η _ (Φ y) ε y (solve y) (names d i) (live i)
    rw [← eqn]
    exact rows i
  refine ⟨a.groupBounds_of_released A coords f₀ hf b₀ count names t good.whole x d hraw two,?_⟩
  intro u v nz
  have inj (w : B.ker) (hw : w ≠ 0) : pencilStressReading b w.val ≠ 0 := by
    intro hz
    exact hw (Subtype.ext ((pencilStressReading_injective b) (hz.trans (map_zero _).symm)))
  exact good.ranks_at_source A coords f₀ hf b₀ basic count names t x d b _ _
    (fun i k => materialStress_symm u.val _ _) (fun i k => materialStress_symm v.val _ _)
    (nz.imp (inj u) (inj v)) (fun i => ⟨(hraw i).vanishes u,(hraw i).vanishes v⟩)

/-- Signed group families on the same installed physical pencil. The
ordinary batch used for the two inertia signs and the larger released
ordinary batch carry separate deletion indices. Their common raw field,
cutoff solution and installed coefficient operator are fixed throughout. -/
theorem absoluteEndpoint_signedGroups {Sign Site Meas Color G : Type*} [Countable Sign] [Fintype Meas] [Fintype G]
    (hn : absoluteEndpointThreshold ≤ n)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b₀ : Basis (Fin n) ℝ E)
    (joint : Fin (2*(n/2)) ↪ N) (basic : Fin (n/20) ↪ N) (color : Fin (2*(n/2)) → Bool)
    (count : D → ℕ) (names : ∀ d, Fin (count d) ↪ N) (t : Fin p → ℝ)
    (sold : Sign → ℕ) (signNames : ∀ z, Fin (sold z) ↪ N) (active : Sign → Finset Site)
    (siteNames : Site → Finset (Fin (2*(n/2))))
    (good : ReleasedBasicMaterial A coords f₀ b₀ basic count names t)
    (sign : MaterialRankInertia I (affineGlobalField A f₀ (coords t)) joint basic color sold signNames active siteNames)
    (x : M) (d : D) (z : Sign) (ref : M → EuclideanSpace ℝ (Fin (2*n-1)))
    (href : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2*n-1))) ref x))
    (j : S ≃ₗ[ℝ] SymmetricSquare E) (C : S →L[ℝ] F)
    (b : Basis (Fin n) ℝ (StrongDual ℝ E))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (R : PencilStressCoordinates n →ₗ[ℝ] (normalSpace (I := I) ref x))
    (a : InstalledPencilRows (X:=E) j C b B R) (hC : Function.Surjective C) (w : C.ker) (hw : w ≠ 0)
    (L : MeasuringLayout Meas Color N) (η : Meas → M → ℝ) (Φ : M → N → ℝ) (ε : ℝ)
    (solve : ∀ y, couplingOperator (L.operator η) (ε,y) (Φ y) = fun i => affineGlobalField A f₀ (coords t) i y)
    (live : ∀ i, L.slot (names d i) = none)
    (rows : ∀ i, IsMeasuredSquare b B (mvfderiv I (fun y => Φ y (names d i)) x))
    (signedRows : ∀ i, IsMeasuredSquare b B (mvfderiv I (affineGlobalField A f₀ (coords t) (signNames z i)) x))
    (single : ∀ i, ({i} : Finset _) ∉ (active z).image siteNames →
      IsMeasuredSquare b B (mvfderiv I (affineGlobalField A f₀ (coords t) (joint i)) x))
    (pair : ∀ i k, i ≠ k → color i = color k → ({i,k} : Finset _) ∉ (active z).image siteNames →
      IsMeasuredSquare b B (mvfderiv I (affineGlobalField A f₀ (coords t) (joint i)) x +
        mvfderiv I (affineGlobalField A f₀ (coords t) (joint k)) x))
    (two : ∀ u v, LinearIndependent ℝ ![u,v] →
      finrank ℝ (coefficientDoubleKernel b B u v) ≤ 13603*ceilSqrt n)
    (entries : a.heldTensorEntries) (β : G → StrongDual ℝ E) (mask : G → ℝ) :
    InstalledSignedGroupFamily a hC w 1 β mask ∧ InstalledSignedGroupFamily a hC w (-1) β mask := by
  have dim : finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b₀
  have bounds := a.groupBounds_of_measuredReleased A coords f₀ hf b₀ count names t good.whole x d
    L η Φ ε solve live rows two
  exact sign.signedGroupFamilies (absoluteEndpointThreshold_realSlice hn) dim x z ref href j C b B R a hC w hw
    signedRows single pair bounds entries β mask

end Installed


end CriticalEmbedding.Endpoint
