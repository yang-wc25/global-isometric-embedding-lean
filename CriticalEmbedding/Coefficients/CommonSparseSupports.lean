import CriticalEmbedding.Coefficients.CompactSparseElection
import CriticalEmbedding.Incidence.LargeSupportM1
import CriticalEmbedding.Incidence.RegisteredFundingFrame

/-!
# One sparse election for all short isolated supports

The full elementary name space need not have a bounded total number
of allowed diagonal entries. Each chosen short support adds only its
own diagonals. The finite union over those graphs is taken before
specializing the joint numerical coordinates. Both the real and complex
tests then hold on a common conull set of material parameters.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set MeasureTheory Module Continuation CriticalEmbedding.Incidence Manifold
open scoped Classical BigOperators Topology ContDiff AtlasParameterInstances

abbrev SparseStarMenu (n v C Δ : ℕ) :=
  {g : Fin v → Finset (Fin v) // (∀ j, (g j).card ≤ Δ+1) ∧
    (∑ j : Fin v, (g j).card) ≤ C*n*(Nat.sqrt n+1)}

section Menu

variable {O U A L B R J N E H M : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J] [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {n v h d p q : ℕ}

/-- The real and complex conclusions required of one chart value and one
allowed graph. The complex statement quantifies over every near-full
material plane after fixing all the data. -/
def realTwoComplexSixteen (star : Fin v → Finset (Fin v)) (P : Matrix (Fin n) (Fin v) ℝ) : Prop :=
  (∀ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm → (∀ i j, j ∉ star i → D i j = 0) →
    P*D*P.transpose = 0 → D.rank ≤ 2) ∧
  ∀ a ≥ n-2, ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a →
    ∀ D : Matrix (Fin v) (Fin v) ℂ, D.IsSymm → (∀ i j, j ∉ star i → D i j = 0) →
      (H₀*P.map (algebraMap ℝ ℂ))*D*(H₀*P.map (algebraMap ℝ ℂ)).transpose = 0 → D.rank ≤ 16

/-- Take the union in the joint real coordinates before specializing
the numerical point. The good numerical section can therefore be used
for every admissible graph, including different sets of genuine
isolated diagonals and different retained sublists. -/
theorem ae_common_sparse_support_menu
    (C : ℕ) (hn : max (sparseCommonTail C) (absoluteBoundedSparseGramFee C).choose ≤ n)
    (joint : FullJointCells O U A L B R J n ≃ Fin q) (idx : RegisteredInputs L R U J × Fin n ≃ Fin d)
    (ord : Fin v ≃ RegisteredNames O A B J)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (s : Fin (selectedRegisterWidth n) ↪ R) (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (num : (Fin h → ℝ) ≃L[ℝ] JointNumberSpace O U A L B R)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) :
    ∀ᵐ w ∂(volume : Measure (Fin h → ℝ)), smallNumericalRegisters (J := J) (10000*(Δ+1)) (num w) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (c : atlas.centers) x, x ∈ (extChartAt I (c : M)).target →
        let α := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding (c : M) (coords t,x)
        ∀ g : SparseStarMenu n v C Δ, realTwoComplexSixteen g.val (realSparseMaterialColumns ord (num w) α) := by
  let a := n-2
  let C₀ := (sparseJointSplit h p).trans (num.prodCongr coords)
  let T := SparseStarMenu n v C Δ
  let read (c : atlas.centers) := affineRestrictedElementaryReadings atlas f₀ b names
    (Equiv.refl (Fin n)).toEmbedding (c : M)
  let P (c : atlas.centers) (t : Fin (h+p) → ℝ) (x : E) := jointFullMaterial joint ord
    (realCoefficientSlice q (affineJointRealJet joint atlas C₀ f₀ b names (c : M) (t,x)))
  let big (u : T × atlas.centers) := Prod.fst '' {y ∈ (univ : Set (Fin (h+p) → ℝ)) ×ˢ
      (extChartAt I (u.2 : M)).target |
    let B₀ := P u.2 y.1 y.2
    ∃ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a ∧ ∃ D : Matrix (Fin v) (Fin v) ℂ,
      D.IsSymm ∧ 10000 < D.rank ∧ (∀ i j, j ∉ u.1.val i → D i j = 0) ∧ (H₀*B₀)*D*(H₀*B₀).transpose = 0}
  have htail := (le_max_left _ _).trans hn
  have hnnine : (nineGraph_realBudget C).choose ≤ n := by dsimp [sparseCommonTail] at htail; omega
  have hnbig : max 600 (max (inertiaSquareRootReserve C).choose (largeProjectedSparseRealBill C).choose) ≤ n := by
    dsimp [sparseCommonTail] at htail
    omega
  have hE : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have hbig (u : T × atlas.centers) : volume (big u) = 0 := by
    have hreg := affineJointRealJet_regular joint atlas C₀ f₀ hf b names (u.2 : M)
    exact jointLargeAllComplexPlanes_projection_null C hnbig (a := a) le_rfl (Nat.sub_le _ _) joint ord o l s
      u.1.val Δ hΔ u.1.property.1 u.1.property.2 (extChartAt I (u.2 : M)).target
      (isOpen_extChartAt_target (I := I) (u.2 : M)) (affineJointRealJet joint atlas C₀ f₀ b names (u.2 : M))
      hreg.1 hreg.2 (by rw [hE]; omega)
  have hbigAE := (measurePreserving_jointParameterCoordinates h p).quasiMeasurePreserving.ae
    (measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hbig))
  have hsections := Measure.ae_ae_of_ae_prod (p := fun z => jointParameterCoordinates h p z ∉ ⋃ i, big i) hbigAE
  filter_upwards [hsections] with w hwbig
  intro hw
  let V₀ (c : atlas.centers) := (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I (c : M)).target
  let Bℂ (c : atlas.centers) (y : (Fin p → ℝ) × E) := actualSparseColumns ord (num w) (read c (coords y.1,y.2))
  let Bℝ (c : atlas.centers) (y : (Fin p → ℝ) × E) := realSparseMaterialColumns ord (num w) (read c (coords y.1,y.2))
  let small (u : T × atlas.centers) := Prod.fst '' {y ∈ V₀ u.2 |
    ∃ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a ∧ ∃ D : Matrix (Fin v) (Fin v) ℂ, D.IsSymm ∧ D ≠ 0 ∧
      (∀ i j, j ∉ u.1.val i → D i j = 0) ∧ 17 ≤ D.rank ∧ D.rank ≤ 10000 ∧
        (H₀*Bℂ u.2 y)*D*(H₀*Bℂ u.2 y).transpose = 0}
  let realBad (u : T × atlas.centers) := Prod.fst '' {y ∈ V₀ u.2 | ∃ D : Matrix (Fin v) (Fin v) ℝ,
    D.IsSymm ∧ D ≠ 0 ∧ (∀ i j, j ∉ u.1.val i → D i j = 0) ∧ 3 ≤ D.rank ∧ D.rank ≤ 10000 ∧
      Bℝ u.2 y*D*(Bℝ u.2 y).transpose = 0}
  have hsmall (u : T × atlas.centers) : volume (small u) = 0 :=
    fixedNumericalSmallSparse_section_null C hnnine (a := a) le_rfl (Nat.sub_le _ _) idx ord (num w) u.1.val
      Δ hΔ u.1.property.1 hw atlas coords f₀ hf b names (u.2 : M)
  have hreal (u : T × atlas.centers) : volume (realBad u) = 0 :=
    fixedNumericalFullReal_section_null C ((le_max_right _ _).trans hn) ord (num w) u.1.val Δ hΔ u.1.property.1
      hw atlas coords f₀ hf b names (u.2 : M)
  filter_upwards [hwbig,measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hsmall),
    measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hreal)] with t hb hs hr
  intro c x hx
  dsimp only
  intro g
  let Q := Bℂ c (t,x)
  let R₀ := Bℝ c (t,x)
  let φ := algebraMap ℝ ℂ
  let j := jointParameterCoordinates h p (w,t)
  have hj : C₀ j = (num w,coords t) := congrArg (num.prodCongr coords) (sparseJointSplit_pair w t)
  have he : P c j x = Q := by
    change jointFullMaterial joint ord (realCoefficientSlice q (assemblePhysicalJet joint
      ((C₀ j).1,read c ((C₀ j).2,x)))) = _
    rw [hj]
    exact jointFullMaterial_eq_actualSparseColumns joint ord _ _
  have hR : R₀.map φ = Q := realSparseMaterialColumns_map _ _ _
  have hcomplex (a' : ℕ) (ha' : n-2 ≤ a') (H₀ : Matrix (Fin a') (Fin n) ℂ) (hH : H₀.rank = a')
      (D : Matrix (Fin v) (Fin v) ℂ) (hD : D.IsSymm) (hstar : ∀ i j, j ∉ g.val i → D i j = 0)
      (hz : (H₀*R₀.map φ)*D*(H₀*R₀.map φ).transpose = 0) : D.rank ≤ 16 := by
    apply allLargerPlanes_sparseRank (a := a) (R₀.map φ) D ha' _ H₀ hH hz
    intro G hG hzero
    rw [hR] at hzero
    have hmax : D.rank ≤ 10000 := by
      by_contra! hlarge
      apply hb (mem_iUnion.mpr ⟨(g,c),(j,x),⟨⟨mem_univ _,hx⟩,G,hG,D,hD,hlarge,hstar,?_⟩,rfl⟩)
      rw [he]
      exact hzero
    by_contra! h₁₇
    have hnz : D ≠ 0 := by intro h; simp [h] at h₁₇
    exact hs (mem_iUnion.mpr ⟨(g,c),(t,x),⟨⟨mem_univ _,hx⟩,G,hG,D,hD,hnz,hstar,by omega,hmax,hzero⟩,rfl⟩)
  refine ⟨?_,hcomplex⟩
  intro D hD hstar hz
  have hsym : (D.map φ).IsSymm := by ext i j; exact congrArg φ (hD.apply i j)
  have hsupp (i j : Fin v) (hh : j ∉ g.val i) : D.map φ i j = 0 := by simp [Matrix.map_apply,hstar i j hh]
  have hz' : R₀.map φ * D.map φ * (R₀.map φ).transpose = 0 := by
    change R₀ * D * R₀.transpose = 0 at hz
    rw [show (R₀.map φ).transpose = R₀.transpose.map φ from rfl, ← Matrix.map_mul,
      ← Matrix.map_mul,hz,Matrix.map_zero _ (map_zero _)]
  have hc := hcomplex n (Nat.sub_le _ _) 1 (by simp) (D.map φ) hsym hsupp (by simpa using hz')
  have hbound := (realMatrixRank_le_complexRank D).trans hc
  by_contra! h₃
  have hnz : D ≠ 0 := by intro h; simp [h] at h₃
  exact hr (mem_iUnion.mpr ⟨(g,c),(t,x),⟨⟨mem_univ _,hx⟩,D,hD,hnz,hstar,by omega,by omega,hz⟩,rfl⟩)

/-- Every nonempty open numerical region contains a common sparse section. -/
theorem electCommonSparseSupportMenu
    (C : ℕ) (hn : max (sparseCommonTail C) (absoluteBoundedSparseGramFee C).choose ≤ n)
    (joint : FullJointCells O U A L B R J n ≃ Fin q) (idx : RegisteredInputs L R U J × Fin n ≃ Fin d)
    (ord : Fin v ≃ RegisteredNames O A B J)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (s : Fin (selectedRegisterWidth n) ↪ R) (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (num : (Fin h → ℝ) ≃L[ℝ] JointNumberSpace O U A L B R)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) (V : Set (JointNumberSpace O U A L B R)) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ w ∈ V, smallNumericalRegisters (J := J) (10000*(Δ+1)) w ∧
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (c : atlas.centers) x, x ∈ (extChartAt I (c : M)).target →
        let α := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding (c : M) (coords t,x)
        ∀ g : SparseStarMenu n v C Δ, realTwoComplexSixteen g.val (realSparseMaterialColumns ord w α) := by
  have hsections := ae_common_sparse_support_menu C hn joint idx ord o l s Δ hΔ atlas coords num f₀ hf b names
  let K := 10000*(Δ+1)
  have htail := (le_max_left _ _).trans hn
  have hncap : (absoluteSmallPivotRegisterCapacity C).choose ≤ n := by dsimp [sparseCommonTail] at htail; omega
  have hcap := (absoluteSmallPivotRegisterCapacity C).choose_spec n hncap Δ hΔ
  have hK : K ≤ selectedRegisterWidth n := hcap.trans (min_le_left _ _)
  have ho : K ≤ Fintype.card U := hK.trans (by simpa using Fintype.card_le_of_injective o o.injective)
  have hl : K ≤ Fintype.card L := hK.trans (by simpa using Fintype.card_le_of_injective l l.injective)
  have hr : K ≤ Fintype.card R := hK.trans (by simpa using Fintype.card_le_of_injective s s.injective)
  let U₀ := V ∩ {w | smallNumericalRegisters (J := J) K w}
  have hU : IsOpen U₀ := hV.inter (smallNumericalRegisters_open K)
  have hn₀ : U₀.Nonempty := smallNumericalRegisters_in_open
    (O := O) (U := U) (A := A) (L := L) (B := B) (R := R) (J := J) K ho hl hr V hV hne
  obtain ⟨w₀,hw₀⟩ := hn₀
  have hnumOpen : IsOpen (num ⁻¹' U₀) := hU.preimage num.continuous
  have hnumNon : (num ⁻¹' U₀).Nonempty := ⟨num.symm w₀,by simpa using hw₀⟩
  obtain ⟨w,hw,hwbig⟩ := ((frequently_ae_mem_iff.mpr (hnumOpen.measure_pos volume hnumNon).ne').and_eventually
    hsections).exists
  exact ⟨num w,hw.1,hw.2,hwbig hw.2⟩

end Menu

section ShortDiagonals

variable {v q k n : ℕ}

/-- Enlarge a fixed special graph only at the named genuine diagonals
on the current support. -/
def includeIsolatedDiagonals (base : Fin v → Finset (Fin v)) (T : Finset (Fin v))
    (i : Fin v) : Finset (Fin v) := if i ∈ T then insert i (base i) else base i

theorem includeIsolatedDiagonals_bill (base : Fin v → Finset (Fin v)) (T : Finset (Fin v)) :
    (∀ i, (includeIsolatedDiagonals base T i).card ≤ (base i).card+1) ∧
    (∑ i : Fin v, (includeIsolatedDiagonals base T i).card) ≤ (∑ i : Fin v, (base i).card)+T.card := by
  have hone (i : Fin v) : (includeIsolatedDiagonals base T i).card ≤
      (base i).card + (if i ∈ T then 1 else 0) := by
    split_ifs with hi
    · simpa [includeIsolatedDiagonals,hi] using Finset.card_insert_le i (base i)
    · simp [includeIsolatedDiagonals,hi]
  constructor
  · intro i
    by_cases hi : i ∈ T
    · simpa [hi] using hone i
    · simp [includeIsolatedDiagonals,hi]
  · calc
      _ ≤ ∑ i : Fin v, ((base i).card + if i ∈ T then 1 else 0) := Finset.sum_le_sum fun i _ => hone i
      _ = _ := by simp [Finset.sum_add_distrib]

theorem baseStar_subset_diagonals (base : Fin v → Finset (Fin v)) (T : Finset (Fin v)) (i : Fin v) :
    base i ⊆ includeIsolatedDiagonals base T i := by
  by_cases hi : i ∈ T <;> simp [includeIsolatedDiagonals,hi]

theorem shortSupport_star_in_menu (C : ℕ) (base : Fin v → Finset (Fin v)) (T : Finset (Fin v))
    (hdeg : ∀ i, (base i).card ≤ C*(Nat.sqrt n+1)+1)
    (hbase : (∑ i : Fin v, (base i).card) ≤ C*n*(Nat.sqrt n+1)) (hT : T.card ≤ 3*n) :
    (∀ j, (includeIsolatedDiagonals base T j).card ≤ (C*(Nat.sqrt n+1)+1)+1) ∧
    (∑ j : Fin v, (includeIsolatedDiagonals base T j).card) ≤ (C+3)*n*(Nat.sqrt n+1) := by
  obtain ⟨hone,hall⟩ := includeIsolatedDiagonals_bill base T
  refine ⟨fun j => (hone j).trans (Nat.add_le_add_right (hdeg j) 1),?_⟩
  apply hall.trans
  calc
    _ ≤ C*n*(Nat.sqrt n+1)+3*n := Nat.add_le_add hbase hT
    _ ≤ (C+3)*n*(Nat.sqrt n+1) := by nlinarith [Nat.zero_le (n*Nat.sqrt n)]

/-- The support of the actual coefficient combination determines the
menu entry. If an unrelated coefficient vanishes, its isolated
diagonal is absent from the dimension bill. The optional public
blocks only use the base star. -/
theorem combination_supported_on_its_named_diagonals
    (base : Fin v → Finset (Fin v)) (unrelated : Finset (Fin q)) (owner : Fin q → Fin v)
    (rows : Fin q → Matrix (Fin v) (Fin v) ℝ) (blocks : Fin k → Matrix (Fin v) (Fin v) ℝ)
    (hspecial : ∀ j ∉ unrelated, ∀ i l, l ∉ base i → rows j i l = 0)
    (hdiag : ∀ j ∈ unrelated, ∀ i l, i ≠ owner j ∨ l ≠ owner j → rows j i l = 0)
    (hblocks : ∀ j i l, l ∉ base i → blocks j i l = 0)
    (u : Fin q → ℝ) (t : Fin k → ℝ) :
    let active := unrelated.filter (fun j => u j ≠ 0)
    let T := active.image owner
    T.card ≤ unrelatedCount unrelated u ∧
    ∀ i l, l ∉ includeIsolatedDiagonals base T i →
      (combination rows u + combination blocks t) i l = 0 := by
  let active := unrelated.filter (fun j => u j ≠ 0)
  let T := active.image owner
  refine ⟨Finset.card_image_le,?_⟩
  intro i l hl
  have hb : l ∉ base i := fun h => hl (baseStar_subset_diagonals base T i h)
  have hZ (j : Fin q) : u j * rows j i l = 0 := by
    by_cases hu : u j=0
    · rw [hu,zero_mul]
    by_cases hj : j ∈ unrelated
    · have hpos : owner j ∈ T := Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hu⟩,rfl⟩
      apply mul_eq_zero_of_right
      apply hdiag j hj i l
      by_contra! h
      have hi : i ∈ T := h.1.symm ▸ hpos
      have hil : l=i := h.2.trans h.1.symm
      apply hl
      change l∈includeIsolatedDiagonals base T i
      rw [includeIsolatedDiagonals,if_pos hi,hil]
      exact Finset.mem_insert_self _ _
    · rw [hspecial j hj i l hb,mul_zero]
  have hB (j : Fin k) : t j * blocks j i l = 0 := by rw [hblocks j i l hb,mul_zero]
  change (∑ j : Fin q, u j • rows j) i l + (∑ j : Fin k, t j • blocks j) i l = 0
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_zero (fun j _ => hZ j),Finset.sum_eq_zero (fun j _ => hB j),add_zero]

private theorem combination_symmetric {I : Type*} [Fintype I]
    (rows : Fin q → Matrix I I ℝ) (hs : ∀ i, (rows i).IsSymm) (u : Fin q → ℝ) :
    (combination rows u).IsSymm := by
  ext a b
  change (∑ i : Fin q, u i • rows i) b a = (∑ i : Fin q, u i • rows i) a b
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z => u i*z) ((hs i).apply a b)

/-- Actual fixed-plane rank exclusion on full material data, for every
short unrelated list, including arbitrary coefficients of both allowed
public blocks. No diagrams with all q unrelated diagonals are charged. -/
theorem shortNamedRows_fixedPlaneRankExclusion
    (C : ℕ) (P : Matrix (Fin n) (Fin v) ℝ)
    (hall : ∀ g : SparseStarMenu n v (C+3) (C*(Nat.sqrt n+1)+1), realTwoComplexSixteen g.val P)
    (base : Fin v → Finset (Fin v)) (hdeg : ∀ i, (base i).card ≤ C*(Nat.sqrt n+1)+1)
    (htotal : (∑ i : Fin v, (base i).card) ≤ C*n*(Nat.sqrt n+1))
    (unrelated : Finset (Fin q)) (owner : Fin q → Fin v)
    (rows : Fin q → Matrix (Fin v) (Fin v) ℝ) (blocks : Fin k → Matrix (Fin v) (Fin v) ℝ)
    (hrows : ∀ i, (rows i).IsSymm) (hbs : ∀ i, (blocks i).IsSymm)
    (hspecial : ∀ j ∉ unrelated, ∀ i l, l ∉ base i → rows j i l = 0)
    (hdiag : ∀ j ∈ unrelated, ∀ i l, i ≠ owner j ∨ l ≠ owner j → rows j i l = 0)
    (hblocks : ∀ j i l, l ∉ base i → blocks j i l = 0) :
    FixedPlaneRankExclusion n P rows blocks unrelated := by
  intro u t hcount hzero
  let T := (unrelated.filter fun j => u j ≠ 0).image owner
  have ht := combination_supported_on_its_named_diagonals base unrelated owner rows blocks hspecial hdiag hblocks u t
  let g : SparseStarMenu n v (C+3) (C*(Nat.sqrt n+1)+1) := ⟨includeIsolatedDiagonals base T,
    shortSupport_star_in_menu C base T hdeg htotal (ht.1.trans hcount)⟩
  exact (hall g).1 _ ((combination_symmetric rows hrows u).add (combination_symmetric blocks hbs t)) ht.2 hzero

/-- Combining the uncharged long-support branch with the just-elected
short-support graphs gives the actual rank-two conclusion on this
original baseline relation. -/
theorem fullNamedRows_rank_two
    (C : ℕ) (P : Matrix (Fin n) (Fin v) ℝ)
    (hall : ∀ g : SparseStarMenu n v (C+3) (C*(Nat.sqrt n+1)+1), realTwoComplexSixteen g.val P)
    (base : Fin v → Finset (Fin v)) (hdeg : ∀ i, (base i).card ≤ C*(Nat.sqrt n+1)+1)
    (htotal : (∑ i : Fin v, (base i).card) ≤ C*n*(Nat.sqrt n+1))
    (unrelated : Finset (Fin q)) (owner : Fin q → Fin v)
    (rows : Fin q → Matrix (Fin v) (Fin v) ℝ) (blocks : Fin k → Matrix (Fin v) (Fin v) ℝ)
    (hrows : ∀ i, (rows i).IsSymm) (hbs : ∀ i, (blocks i).IsSymm)
    (hspecial : ∀ j ∉ unrelated, ∀ i l, l ∉ base i → rows j i l = 0)
    (hdiag : ∀ j ∈ unrelated, ∀ i l, i ≠ owner j ∨ l ≠ owner j → rows j i l = 0)
    (hblocks : ∀ j i l, l ∉ base i → blocks j i l = 0)
    (u : Fin q → ℝ) (t : Fin k → ℝ)
    (hlong : 3*n < unrelatedCount unrelated u → evaluate P (combination rows u + combination blocks t) ≠ 0)
    (hz : evaluate P (combination rows u + combination blocks t) = 0) :
    (combination rows u + combination blocks t).rank ≤ 2 := by
  have hshort := shortNamedRows_fixedPlaneRankExclusion C P hall base hdeg htotal unrelated owner rows blocks
    hrows hbs hspecial hdiag hblocks
  have hsmall : FixedPlaneRankExclusion n ((1 : Matrix (Fin n) (Fin n) ℝ)*P) rows blocks unrelated := by
    simpa using hshort
  exact LargeSupport.rank_le_two_of_two_support_tests P 1 rows blocks unrelated hsmall u t hlong hz

end ShortDiagonals

section Physical

open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedGraph CriticalEmbedding.Incidence.FundedInventory
  CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.FundedBaseline
  CriticalEmbedding.Incidence.OldClassification CriticalEmbedding.Incidence.OldRows
  CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.BaselineBlocks

local instance commonSparsePoints (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance commonSparseFlags (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

variable {n v q h d p qjet : ℕ} {I₀ L R U N E H M : Type*} [Fintype I₀] [Fintype L] [Fintype R]
  [Fintype U] [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- Apply the counted physical stars of the retained layout to the
actual full funded formal matrix, including angles, pulses and both
Hessian blocks. Each mark picks the pattern of its own ordinary
coefficients from the same previously elected family. -/
theorem retainedShortFormal_rank_two (hn : 9 ≤ n) (e : Fin v ≃ PhysicalVertices n I₀)
    (P : Matrix (Fin n) (PhysicalVertices n I₀) ℝ)
    (hall : ∀ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
      realTwoComplexSixteen g.val (P.submatrix id e))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0) :
    let pos : 0 < n := by omega
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    ∀ mark : PhysicalRegister.Mark n q pos I₀,
      unrelatedCount (ordinarySlots mark.name) (fun j => mark.pulse j * mark.relation j) ≤ 3*n →
      evaluate P (mark.table layout) = 0 → (mark.table layout).rank ≤ 2 := by
  let pos : 0 < n := by omega
  let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
  obtain ⟨stars,hdegree,_,htotal,_,hgraph⟩ := retained_sparse_inventory (q := q) hn e l r hl hr
  change ∀ mark : PhysicalRegister.Mark n q pos I₀, _ → _ → _
  intro mark hcount hzero
  obtain ⟨hsym,K,_,hsupp⟩ := hgraph mark.enabled mark.shift mark.shift_ne_zero mark.name mark.receiver
    mark.pulse mark.amplitude mark.strength mark.character mark.code mark.angle₁ mark.angle₂ mark.relation hcount
  let g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)) := ⟨stars K,hdegree K,htotal K⟩
  let D := mark.table layout
  have hz : P.submatrix id e * D.submatrix e e * (P.submatrix id e).transpose = 0 :=
    (PhysicalRegister.congruence_reindex e P D).trans hzero
  have h := (hall g).1 (D.submatrix e e) hsym hsupp hz
  rwa [D.rank_submatrix e e] at h

/-- The in-order registered matrix and the physical old/master/isolate
matrix have precisely the same entries after the canonical relabeling. -/
theorem realSparseColumns_physicalFrame (e : Fin v ≃ PhysicalVertices n I₀)
    (w : JointNumberSpace (OldLine n) U (Bank n) L (Bank n) R)
    (α : RawNames n I₀ L R U → Fin n → ℝ) :
    realSparseMaterialColumns (e.trans channel) w α =
      (frame (fun t => w (.inr (.inr t))) (fun o l => w (.inl (o,l)))
        (fun o r => w (.inr (.inl (o,r)))) α).submatrix id e := by
  ext k j
  let oL := Matrix.of fun (o : OldLine n) (l : L) => w (.inl (o,l))
  let oR := Matrix.of fun (o : OldLine n) (r : R) => w (.inr (.inl (o,r)))
  let oU := Matrix.of fun (o : OldLine n) (u : U) => w (.inr (.inr (.inl (o,u))))
  let left := Matrix.of fun (a : Bank n) (l : L) => w (.inr (.inr (.inr (.inl (a,l)))))
  let right := Matrix.of fun (b : Bank n) (r : R) => w (.inr (.inr (.inr (.inr (b,r)))))
  exact congrFun (congrFun (registeredSampleMap_apply oL oR oU left right α) (channel (e j))) k

/-- The physical short-support test has been elected on the actual
smooth scalar family. No sparse rank assumption about an actual
relation is among the hypotheses. Every numerical row belongs to the
single elected tuple and the underlying fields can be kept in any
nonempty material-parameter region. -/
theorem electPhysicalShortFormalRank
    (hn : max 9 (max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose) ≤ n)
    (e : Fin v ≃ PhysicalVertices n I₀)
    (joint : FullJointCells (OldLine n) U (Bank n) L (Bank n) R (Free n I₀) n ≃ Fin qjet)
    (idx : RawNames n I₀ L R U × Fin n ≃ Fin d)
    (o : Fin (selectedRegisterWidth n) ↪ U) (la : Fin (selectedRegisterWidth n) ↪ L)
    (ra : Fin (selectedRegisterWidth n) ↪ R)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (num : (Fin h → ℝ) ≃L[ℝ] JointNumberSpace (OldLine n) U (Bank n) L (Bank n) R)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RawNames n I₀ L R U ↪ N) (V : Set (JointNumberSpace (OldLine n) U (Bank n) L (Bank n) R))
    (hV : IsOpen V) (hne : V.Nonempty) :
    let pos : 0 < n := by omega
    ∃ w ∈ V, smallNumericalRegisters (J := Free n I₀) (10000*(extendedDegree (oldDegree n)+1)) w ∧
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (c : atlas.centers) x, x ∈ (extChartAt I (c : M)).target →
      let α := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding (c : M) (coords t,x)
      let P := frame (fun z => w (.inr (.inr z))) (fun o l => w (.inl (o,l))) (fun o r => w (.inr (.inl (o,r)))) α
      ∀ (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0),
        let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
        ∀ mark : PhysicalRegister.Mark n q pos I₀,
          unrelatedCount (ordinarySlots mark.name) (fun j => mark.pulse j * mark.relation j) ≤ 3*n →
          evaluate P (mark.table layout) = 0 → (mark.table layout).rank ≤ 2 := by
  have hn9 : 9 ≤ n := (le_max_left _ _).trans hn
  let Δ := extendedDegree (oldDegree n)
  have hΔ : Δ ≤ 6000000000*(Nat.sqrt n+1) := by
    have h := closed_star_846 hn9
    dsimp [Δ]
    omega
  obtain ⟨w,hw,hreg,hall⟩ := electCommonSparseSupportMenu 6000000000 ((le_max_right _ _).trans hn)
    joint idx (e.trans channel) o la ra Δ hΔ atlas coords num f₀ hf b names V hV hne
  refine ⟨w,hw,hreg,?_⟩
  filter_upwards [hall] with t ht
  intro c x hx
  dsimp only
  intro l r hl hr
  apply retainedShortFormal_rank_two hn9 e _ _ l r hl hr
  intro g
  have h := ht c x hx g
  rwa [realSparseColumns_physicalFrame] at h

end Physical

end CriticalEmbedding.Coefficients
