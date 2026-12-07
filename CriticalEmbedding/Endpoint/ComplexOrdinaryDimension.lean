import CriticalEmbedding.Endpoint.SignedGroupAssembly
import CriticalEmbedding.Coefficients.AbsoluteComplexRank
import CriticalEmbedding.Incidence.FundedSparseInventory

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
  omega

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
  change (⟨f (e i) (e j),g (e i) (e j)⟩ : ℂ) =
    ((f (e i) (e j) : ℝ) : ℂ) + Complex.I * ((g (e i) (e j) : ℝ) : ℂ)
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
    simpa only [Matrix.map_mul] using move F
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
  rw [complexCoordinateSquare_zero_parts]
  change (coordinateStress n (LinearMap.BilinForm.toMatrix e f) _ _ = 0 ∧
    coordinateStress n (LinearMap.BilinForm.toMatrix e g) _ _ = 0) ↔ _
  rw [scalar_reading_in_basis,scalar_reading_in_basis]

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
    rfl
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
    simpa only [Matrix.map_mul] using he.symm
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
  obtain ⟨v,frame⟩ := ordinary_frame_at_source (I := I) c x hc b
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
    rw [Matrix.rank_eq_finrank_span_cols,hcol,Set.range_comp,← Submodule.map_span,LinearEquiv.finrank_map_eq]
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
  have bound := whole z hz P hP hne hzero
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
    {b : Basis (Fin n) ℝ (StrongDual ℝ (TangentSpace I x))}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {j : S ≃ₗ[ℝ] SymmetricSquare (TangentSpace I x)} {C : S →L[ℝ] F}
    {R : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows j C b B R)
    (hrow : ∀ i, IsMeasuredSquare b B (mvfderiv I (affineGlobalField A f₀ (coords t) (names d i)) x))
    (q : C.ker) (hq : q ≠ 0) :
    97*n/100 ≤ finrank ℝ (physicalStressBilinear j C q).range := by
  let u := (a.kernelEquiv q).val
  have hu : u ≠ 0 := by
    intro he
    apply hq
    apply a.kernelEquiv.injective
    rw [map_zero]
    exact Subtype.ext he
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
    {b : Basis (Fin n) ℝ (StrongDual ℝ (TangentSpace I x))}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {j : S ≃ₗ[ℝ] SymmetricSquare (TangentSpace I x)} {C : S →L[ℝ] F}
    {R : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows j C b B R)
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
    {b : Basis (Fin n) ℝ (StrongDual ℝ (TangentSpace I x))}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {j : S ≃ₗ[ℝ] SymmetricSquare (TangentSpace I x)} {C : S →L[ℝ] F}
    {R : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows j C b B R)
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
