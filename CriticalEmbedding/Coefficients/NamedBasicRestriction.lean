import CriticalEmbedding.Coefficients.BasicRestrictionElection

/-! Simultaneous rank bounds on all prescribed subregisters of one
basic map. Each tested subregister is an actual sublist of that map.
A single absolute width ratio and additive loss determine the threshold
for the whole family, before the material manifold or its fields. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Function Set Matrix MeasureTheory Module Filter Continuation Manifold CriticalEmbedding.Incidence
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

/-- Uniform integer tail for n ≤ (ratio+1)(width+slack). -/
def namedBasicRestrictionThreshold (C ratio slack : ℕ) : ℕ :=
  max (absoluteComplexRankThreshold C)
    (max (2*(ratio+1)*(slack+1)) (inertiaSquareRootReserve (4*(20*(ratio+1))^2*(C+1))).choose)

theorem namedBasicRestrictionFee {C n m t r width ratio slack : ℕ}
    (hn : namedBasicRestrictionThreshold C ratio slack ≤ n)
    (hwidth : n ≤ (ratio+1)*(width+slack)) (hlo : width-1 ≤ t)
    (ht : t ≤ n) (hr : r ≤ 9*t/10)
    (hinv : (n+1).choose 2 ≤ m+C*n*(Nat.sqrt n+1)) :
    n + Module.finrank ℝ (BasicRestrictionParameters ℝ t (n-t) r) < m := by
  let D := ratio+1
  let H := 20*D
  let S := Nat.sqrt n+1
  let d := t-r
  have hD : 0 < D := by dsimp [D]; omega
  have hH : 0 < H := by dsimp [H]; omega
  have hbase : 2*D*(slack+1) ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have he : (inertiaSquareRootReserve (4*H^2*(C+1))).choose ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have htail : 4*H^2*(C+1)*S ≤ n := by
    have h := (inertiaSquareRootReserve (4*H^2*(C+1))).choose_spec n he (4*H^2*(C+1)*S) le_rfl
    omega
  have hs1 : width+slack ≤ t+(slack+1) := by omega
  have hu : n ≤ D*t+D*(slack+1) := hwidth.trans ((Nat.mul_le_mul_left D hs1).trans_eq (Nat.mul_add _ _ _))
  have hcut : n ≤ H*d := by
    have hc : t ≤ 10*d := by dsimp [d]; omega
    have hh := Nat.mul_le_mul_left D hc
    have hshift : 2*(D*(slack+1)) ≤ n := by simpa only [Nat.mul_assoc] using hbase
    change n ≤ (20*D)*d
    nlinarith only [hu,hshift,hh]
  have hmul : H^2*(4*(C+1)*n*S) ≤ H^2*(d*d) := calc
    _ = n*(4*H^2*(C+1)*S) := by ring
    _ ≤ n*n := Nat.mul_le_mul_left n htail
    _ ≤ (H*d)*(H*d) := Nat.mul_le_mul hcut hcut
    _ = _ := by ring
  have hsquare : 4*(C+1)*n*S ≤ d*d := by
    by_contra! bad
    have contra := Nat.mul_lt_mul_of_pos_left bad (pow_pos hH 2)
    omega
  have htri : d*d ≤ 2*(d+1).choose 2+1 := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel]
    have h : d*d ≤ (d+1)*d := by nlinarith
    omega
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hnS : n ≤ n*S := by simpa using Nat.mul_le_mul_left n hS
  have hnpos : 1 ≤ n := (show 0 < 2*D*(slack+1) by positivity).trans_le hbase
  have hpay : C*n*S+n ≤ (C+1)*n*S := by nlinarith
  have hpositive : 1 ≤ (C+1)*n*S := by omega
  have hcost : C*n*S+n < (d+1).choose 2 := by nlinarith only [hsquare,htri,hpay,hpositive]
  have hf := basicRestrictionParameters_codimension ℝ (u := n-t) (show r ≤ t by omega)
  rw [Nat.add_sub_of_le ht] at hf
  change _ + (d+1).choose 2 = _ at hf
  change (n+1).choose 2 ≤ m+C*n*S at hinv
  omega

section Affine

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N] {n p k C ratio slack : ℕ}

/-- A subregister of width k ≤ n/20 has rank k or k−1 on every chart.
The row and column indices refer to the original scalar firsts. -/
theorem ae_affineSubregisterRanks (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (hdim : Module.finrank ℝ E = n) (names : Fin k ↪ N) (hk : k ≤ n/20) :
    ∀ᵐ h ∂(volume : Measure (Fin p → ℝ)), ∀ c : A.centers, ∀ y ∈ (extChartAt I c.val).target,
      let P := Matrix.of (affineIndependentFirstMatrix A coords f₀ b names c.val (h,y))
      P.rank = k ∨ P.rank = k-1 := by
  let P (c : A.centers) (h : Fin p → ℝ) (y : E) := Matrix.of (affineIndependentFirstMatrix A coords f₀ b names c.val (h,y))
  have hall : ∀ᵐ h ∂(volume : Measure (Fin p → ℝ)), ∀ c : A.centers, ∀ y ∈ (extChartAt I c.val).target,
      k-1 ≤ (P c h y).rank := by
    by_cases ht : k < 2
    · exact Filter.Eventually.of_forall fun _ _ _ _ => by omega
    · let R := k-2
      have hfee : Module.finrank ℝ E < (n-R)*(k-R) := by
        have hr : k-R = 2 := by dsimp [R]; omega
        rw [hdim,hr]
        dsimp [R]
        omega
      let bad (c : A.centers) := {h : Fin p → ℝ | ∃ y ∈ (extChartAt I c.val).target, (P c h y).rank ≤ R}
      have hz (c : A.centers) : volume (bad c) = 0 := affineIndependentRankProjectionNull A coords f₀ hf b names c.val hfee
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hz)] with h hh
      intro c y hy
      have hn : ¬ (P c h y).rank ≤ R := fun hl => hh (mem_iUnion.mpr ⟨c,y,hy,hl⟩)
      dsimp [R] at hn
      omega
  filter_upwards [hall] with h hh
  intro c y hy
  have hlow := hh c y hy
  have hhigh := (P c h y).rank_le_width
  change (P c h y).rank = k ∨ (P c h y).rank = k-1
  omega

/-- Every member uses its prescribed embedding in the one basic map,
including overlapping subregisters. The ordinary list for each deletion
is independent of the basic map as a whole. -/
theorem ae_namedBasicRestrictionRank {Reg Deletion : Type*} [Countable Reg] [Countable Deletion]
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (hdim : Module.finrank ℝ E = n) (basic : Fin (n/20) ↪ N)
    (width : Reg → ℕ) (part : ∀ a, Fin (width a) ↪ Fin (n/20))
    (hwidth : ∀ a, n ≤ (ratio+1)*(width a+slack))
    (count : Deletion → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (hdis : ∀ d, Disjoint (range basic) (range (live d))) (hn : namedBasicRestrictionThreshold C ratio slack ≤ n)
    (hinv : ∀ d, (n+1).choose 2 ≤ count d+C*n*(Nat.sqrt n+1)) :
    ∀ᵐ y ∂(volume : Measure (Fin p → ℝ)), ∀ (c : A.centers) (x : E), x ∈ (extChartAt I c.val).target → ∀ a,
      let P := Matrix.of (affineIndependentFirstMatrix A coords f₀ b ((part a).trans basic) c.val (y,x))
      (P.rank = width a ∨ P.rank = width a-1) ∧ ∀ d, ∀ Q : Matrix (Fin n) (Fin n) ℂ, Q ≠ 0 → Q.IsSymm →
        (∀ i, complexCoordinateSquare Q (fun l => affineIndependentFirstMatrix A coords f₀ b (live d) c.val (y,x) l i) = 0) →
        49*n/50 < Q.rank ∧ 9*P.rank < 10*(basicStressRestriction (P.map (algebraMap ℝ ℂ)) Q).rank := by
  have ha : absoluteComplexRankThreshold C ≤ n := (le_max_left _ _).trans hn
  have hn100 : 100 ≤ n := (le_max_right _ _).trans ha
  let named (a : Reg) := (part a).trans basic
  let B (c : A.centers) (a : Reg) := affineIndependentFirstMatrix A coords f₀ b (named a) c.val
  let jet (c : A.centers) (d : Deletion) := fun z i j => affineIndependentFirstMatrix A coords f₀ b (live d) c.val z j i
  let U (c : A.centers) := (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I c.val).target
  have habs := ae_affineOrdinaryComplexRank A coords f₀ hf b count live hdim ha hinv
  have hparts : ∀ᵐ y ∂(volume : Measure (Fin p → ℝ)), ∀ a (c : A.centers), ∀ x ∈ (extChartAt I c.val).target,
      (Matrix.of (B c a (y,x))).rank = width a ∨ (Matrix.of (B c a (y,x))).rank = width a-1 :=
    ae_all_iff.mpr fun a => ae_affineSubregisterRanks A coords f₀ hf b hdim (named a)
      (by simpa using Fintype.card_le_of_injective (part a) (part a).injective)
  have hall : ∀ᵐ y ∂(volume : Measure (Fin p → ℝ)), ∀ a c d x, (y,x) ∈ U c →
      let P := Matrix.of (B c a (y,x))
      width a-1 ≤ P.rank → ∀ Q : Matrix (Fin n) (Fin n) ℂ, Q ≠ 0 → Q.IsSymm →
        (∀ i, complexCoordinateSquare Q (jet c d (y,x) i) = 0) →
        9*P.rank < 10*(basicStressRestriction (P.map (algebraMap ℝ ℂ)) Q).rank := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun c => ae_all_iff.mpr fun d => ?_
    have hsub : range (named a) ⊆ range basic := fun _ ⟨i,hi⟩ => ⟨part a i,hi⟩
    obtain ⟨hB,hj,hl⟩ := actualBasicOrdinaryJets_regular A coords f₀ hf b c.val (named a) (live d) ((hdis d).mono_left hsub)
    apply ae_basicRestriction_of_fixed_lifts_ge (width a-1) (B c a) (jet c d) (U c)
      (isOpen_univ.prod (isOpen_extChartAt_target (I := I) c.val)) hB hj hl
    · intro t ht hlo r hr
      rw [hdim]
      exact namedBasicRestrictionFee hn (hwidth a) hlo ht hr (hinv d)
    · filter_upwards [habs] with y hy
      intro x hx
      apply realRankReserve_of_complex
      intro Q hQ hs hz
      have hh := hy c x hx.2 d Q hQ hs hz
      omega
  filter_upwards [habs,hparts,hall] with y hbase hparts h
  intro c x hx a P
  have ht := hparts a c x hx
  have hl : width a-1 ≤ P.rank := by change _ ≤ (Matrix.of (B c a (y,x))).rank; rcases ht with h|h <;> rw [h] <;> omega
  refine ⟨ht,fun d Q hQ hs hz => ⟨hbase c x hx d Q hQ hs hz,?_⟩⟩
  exact h a c d x ⟨mem_univ _,hx⟩ hl Q hQ hs hz

end Affine

/-- The full basic map, its two disjoint master subregisters, and the
remaining basic coordinates used by the old numerical rows. -/
inductive RetainedBasicRegister
  | full | left | right | unused
  deriving DecidableEq

instance : Fintype RetainedBasicRegister where
  elems := {.full, .left, .right, .unused}
  complete x := by cases x <;> simp

def retainedBasicWidth (n : ℕ) : RetainedBasicRegister → ℕ
  | .full => n/20
  | .left | .right => (n/20)/5
  | .unused => n/20-2*((n/20)/5)

/-- These are restrictions of the same basic map, in their original
order: starting at 0, ℓ, and 2ℓ in the three component lists. -/
def retainedBasicPart (n : ℕ) (a : RetainedBasicRegister) : Fin (retainedBasicWidth n a) ↪ Fin (n/20) := by
  cases a with
  | full => exact (Equiv.refl _).toEmbedding
  | left =>
    exact ⟨fun i => ⟨i.val,by have hi := i.isLt; change i.val < (n/20)/5 at hi; omega⟩,
      fun _ _ he => Fin.ext (congrArg (fun z : Fin (n/20) => z.val) he)⟩
  | right =>
    refine ⟨fun i => ⟨(n/20)/5+i.val,by have hi := i.isLt; change i.val < (n/20)/5 at hi; omega⟩,?_⟩
    intro i j he
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg (fun z : Fin (n/20) => z.val) he)
  | unused =>
    refine ⟨fun i => ⟨2*((n/20)/5)+i.val,by
      have hi := i.isLt
      change i.val < n/20-2*((n/20)/5) at hi
      omega⟩,?_⟩
    intro i j he
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg (fun z : Fin (n/20) => z.val) he)

theorem retainedBasicWidth_lower (n : ℕ) (a : RetainedBasicRegister) : n ≤ 100*(retainedBasicWidth n a+1) := by
  cases a <;> simp only [retainedBasicWidth] <;> omega

private def retainedOffset (n : ℕ) : RetainedBasicRegister → ℕ
  | .full | .left => 0
  | .right => n/20/5
  | .unused => 2*(n/20/5)

private theorem retainedBasicPart_val (n : ℕ) (a : RetainedBasicRegister) (i : Fin (retainedBasicWidth n a)) :
    (retainedBasicPart n a i).val = retainedOffset n a + i.val := by
  cases a <;> first | rfl | exact (Nat.zero_add _).symm

private theorem differentRetainedOffsets {n u v : ℕ} (a b : RetainedBasicRegister)
    (ha : a ≠ .full) (hb : b ≠ .full) (hab : a ≠ b)
    (hu : u < retainedBasicWidth n a) (hv : v < retainedBasicWidth n b)
    (eq : retainedOffset n a + u = retainedOffset n b + v) : False := by
  cases a <;> cases b
  all_goals first
    | exact ha rfl
    | exact hb rfl
    | exact hab rfl
    | (simp only [retainedOffset, retainedBasicWidth] at hu hv eq; omega)

theorem retainedBasicParts_disjoint (n : ℕ) :
    Pairwise (fun a b : {a : RetainedBasicRegister // a ≠ .full} =>
      Disjoint (range (retainedBasicPart n a.val)) (range (retainedBasicPart n b.val))) := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  have h := congrArg (fun z : Fin (n/20) => z.val) hj
  change (retainedBasicPart n b j).val = (retainedBasicPart n a i).val at h
  rw [retainedBasicPart_val,retainedBasicPart_val] at h
  have hab : a ≠ b := fun eq => hne (Subtype.ext eq)
  exact differentRetainedOffsets a b ha hb hab i.isLt j.isLt h.symm

section Retained

variable {E H M N Site Color : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [Fintype N]
  [Fintype Site] {n C : ℕ}

/-- Common open-window election on the four actual basic registers.
For any later supported coupling, the ordinary witnesses and the
weighted equations come from the actual solved scalar functions. -/
theorem electMeasuredRetainedBasicRegisters {Deletion : Type*} [Countable Deletion]
    (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (hdim : Module.finrank ℝ E = n)
    (basic : Fin (n/20) ↪ N) (count : Deletion → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (hdis : ∀ d, Disjoint (range basic) (range (live d))) (hn : namedBasicRestrictionThreshold C 99 1 ≤ n)
    (hinv : ∀ d, (n+1).choose 2 ≤ count d+C*n*(Nat.sqrt n+1))
    (region : Set (FiniteJetParameters A N)) (ho : IsOpen region) (hne : region.Nonempty) :
    let coords := globalAtlasCoordinates (N := N) A
    ∃ t, coords t ∈ region ∧ ∀ (L : MeasuringLayout Site Color N) (η : Site → M → ℝ),
      (∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (η s)) → (∀ d i, L.slot (live d i) = none) →
      let g := fun x i => affineGlobalField A f₀ (coords t) i x
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (-δ) δ,
        let Φ := fun x => couplingInverse (L.operator η) (ε,x) (g x)
        ContMDiff I 𝓘(ℝ,N → ℝ) ∞ Φ ∧ (∀ x, couplingOperator (L.operator η) (ε,x) (Φ x) = g x) ∧
        ∀ (c : A.centers) (x : E), x ∈ (extChartAt I c.val).target → ∀ a : RetainedBasicRegister,
          let B := Matrix.of fun j i => scalarChartFirst g b (extChartAt I c.val).symm x (basic (retainedBasicPart n a i)) j
          (B.rank = retainedBasicWidth n a ∨ B.rank = retainedBasicWidth n a-1) ∧
          ∀ d, ∀ Q : Matrix (Fin n) (Fin n) ℂ, Q ≠ 0 → Q.IsSymm → ∀ wt : Fin (count d) → ℂ,
            (∀ i, wt i ≠ 0) →
            (∀ i, wt i * complexCoordinateSquare Q (scalarChartFirst Φ b (extChartAt I c.val).symm x (live d i)) = 0) →
            49*n/50 < Q.rank ∧ 9*B.rank < 10*(basicStressRestriction (B.map (algebraMap ℝ ℂ)) Q).rank := by
  intro coords
  have hall := ae_namedBasicRestrictionRank (ratio := 99) (slack := 1) A coords f₀ hf b hdim basic
    (retainedBasicWidth n) (retainedBasicPart n) (retainedBasicWidth_lower n) count live hdis hn hinv
  have hop := ho.preimage coords.continuous
  obtain ⟨u,hu⟩ := hne
  have hmem : (coords ⁻¹' region).Nonempty := ⟨coords.symm u,by simpa using hu⟩
  obtain ⟨t,ht,hgood⟩ := ((frequently_ae_mem_iff.mpr (hop.measure_pos volume hmem).ne').and_eventually hall).exists
  refine ⟨t,ht,?_⟩
  intro L η hη hlive g
  have hg : ContMDiff I 𝓘(ℝ,N → ℝ) ∞ g := contMDiff_pi_module_iff.mpr fun i =>
    (hf i).add (finiteJetField_contMDiff A (coords t) i)
  obtain ⟨δ,hδ,hsol⟩ := L.exists_solved_material η g hη hg
  refine ⟨δ,hδ,?_⟩
  intro ε hε Φ
  obtain ⟨hΦ,hsolve⟩ := hsol ε hε
  refine ⟨hΦ,hsolve,?_⟩
  intro c x hx a B
  obtain ⟨hr,hallQ⟩ := hgood c x hx a
  refine ⟨hr,?_⟩
  intro d Q hQ hs wt hw hz
  apply hallQ d Q hQ hs
  intro i
  have he := (mul_eq_zero.mp (hz i)).resolve_left (hw i)
  rwa [scalarChartFirst_measured_eq L η g Φ ε hsolve b (extChartAt I c.val).symm x (live d i) (hlive d i)] at he

end Retained

#print axioms namedBasicRestrictionFee
#print axioms ae_namedBasicRestrictionRank
#print axioms retainedBasicParts_disjoint
#print axioms electMeasuredRetainedBasicRegisters
end CriticalEmbedding.Coefficients
