import CriticalEmbedding.Coefficients.ComplexOrdinaryIncidence
import CriticalEmbedding.Coefficients.CanonicalPrimeUniformBounds

/-!
# The absolute complex rank election after releasing the tentative pairs

The ordinary inventory is read as an exact finite inequality: all but
C n (sqrt n + 1) of the symmetric-tensor slots remain independent.
An absolute threshold, selected before the material manifold or scalar
fields, pays every complex rank chart up to 98 percent. The projection
uses the original real affine scalar parameters, including every named
deletion simultaneously. Its rank floor is transported through the
actual measuring solution using unchanged ordinary rows.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Matrix MeasureTheory Module Continuation Manifold CriticalEmbedding.Incidence
open scoped BigOperators ContDiff Topology AtlasParameterInstances

/-- The projective symmetric chart leaves the genuine quadratic deficit
of its missing material directions. This estimate also covers r = 0. -/
theorem symmetricRankChart_deficit {n r : ℕ} (hr : r ≤ n) :
    2*((r+1).choose 2 - 1 + r*(n-r)) + (n-r)*(n-r+1) ≤ n*(n+1) := by
  have htri : 2*((r+1).choose 2 - 1) ≤ (r+1)*r := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel]
    omega
  have hsplit : r+(n-r)=n := Nat.add_sub_of_le hr
  nlinarith

/-- The quadratic missing-rank fee dominates an actual n sqrt n
inventory loss. All quantities are integers, and the material dimension
is included before the projective coordinates. -/
theorem complexRankChartFee {C n r m S : ℕ}
    (hn : 1 ≤ n) (hS : 1 ≤ S) (hr : 50*r ≤ 49*n)
    (htail : 10000*(C+1)*S ≤ n)
    (hinv : (n+1).choose 2 ≤ m+C*n*S) :
    n + ((r+1).choose 2 - 1 + r*(n-r)) < m := by
  have hrn : r ≤ n := by omega
  let k := n-r
  have hnle : n ≤ 50*k := by dsimp [k]; omega
  have hdef := symmetricRankChart_deficit hrn
  have hN : n*(n+1) ≤ 2*((n+1).choose 2)+1 := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm (n+1) n]
    omega
  have hmul := Nat.mul_le_mul_right n htail
  have hSN : n ≤ n*S := by simpa using Nat.mul_le_mul_left n hS
  have hpay : C*n*S+n ≤ (C+1)*n*S := by nlinarith
  have hpositive : 1 ≤ C*n*S+n := by omega
  change 2*((r+1).choose 2 - 1 + r*(n-r)) + k*(k+1) ≤ n*(n+1) at hdef
  zify at hn hS hnle hdef hN hinv hmul hpay hpositive ⊢
  have hprod := mul_nonneg
    (show (0 : ℤ) ≤ 50*(k:ℤ)-(n:ℤ) by omega)
    (show (0 : ℤ) ≤ 50*(k:ℤ)+(n:ℤ) by positivity)
  have hsquare : 4*((C:ℤ)+1)*(n:ℤ)*(S:ℤ) ≤ (k:ℤ)*(k:ℤ) := by
    nlinarith
  nlinarith

/-- A dimension threshold determined only by the absolute inventory
multiplier. The manifold, metric, chart count and scalar fields are all
selected later. -/
def absoluteComplexRankThreshold (C : ℕ) : ℕ :=
  max (inertiaSquareRootReserve (10000*(C+1))).choose 100

private theorem tailTerm_le_reserve (s t : ℕ) : t ≤ 80*(1+s+2*t) := by omega

private theorem lower_rank_cutoff (n : ℕ) (large : 100≤n) : 2≤49*n/50 := by omega

private theorem mul_le_rank_cutoff (n r : ℕ) (h : r≤49*n/50) : 50*r≤49*n := by omega

theorem absoluteComplexRankThreshold_fee (C n m : ℕ)
    (hn : absoluteComplexRankThreshold C ≤ n)
    (hinv : (n+1).choose 2 ≤ m+C*n*(Nat.sqrt n+1)) :
    2 ≤ 49*n/50 ∧ ∀ r ≤ 49*n/50,
      n + ((r+1).choose 2 - 1 + r*(n-r)) < m := by
  have hn0 : (inertiaSquareRootReserve (10000*(C+1))).choose ≤ n := (le_max_left _ _).trans hn
  have hn100 : 100 ≤ n := (le_max_right _ _).trans hn
  have htail : 10000*(C+1)*(Nat.sqrt n+1) ≤ n :=
    (tailTerm_le_reserve (Nat.sqrt n+1) _).trans
      ((inertiaSquareRootReserve (10000*(C+1))).choose_spec n hn0 _ le_rfl)
  refine ⟨lower_rank_cutoff n hn100,?_⟩
  intro r hr
  exact complexRankChartFee ((by decide : 1≤100).trans hn100) (Nat.le_add_left 1 (Nat.sqrt n))
    (mul_le_rank_cutoff n r hr) htail hinv

/-- Every nonzero complex form annihilating the true surviving ordinary
list has rank above the 98-percent cutoff on a conull subset of the
original real parameters. -/
theorem absoluteComplexRank_projection_null {p n m C : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X = n) (hn : absoluteComplexRankThreshold C ≤ n)
    (hinv : (n+1).choose 2 ≤ m+C*n*(Nat.sqrt n+1))
    (O : Set X) (hO : IsOpen O) (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (hjet : ContDiffOn ℝ ∞ jet (univ ×ˢ O))
    (hsub : ∀ t x, x ∈ O → Function.Surjective (fderiv ℝ (fun a => jet (a,x)) t)) :
    volume {t : Fin p → ℝ | ∃ x ∈ O, ∃ P : Matrix (Fin n) (Fin n) ℂ,
      P ≠ 0 ∧ P.IsSymm ∧ P.rank ≤ 49*n/50 ∧
      ∀ i, complexCoordinateSquare P (jet (t,x) i) = 0} = 0 := by
  obtain ⟨hR,hfee⟩ := absoluteComplexRankThreshold_fee C n m hn hinv
  apply lowComplexSymmetricRank_projection_null _ hR O hO jet hjet hsub
  simpa only [hdim] using hfee

section ActualAffineFields

variable {p n m C : ℕ} {N E H M : Type*} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Transpose the actual first table, only changing the reading order. -/
def ordinaryNamedColumns (n m : ℕ) :
    RectBlock n m →L[ℝ] (Fin m → Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)

theorem ordinaryNamedColumns_surjective (n m : ℕ) :
    Function.Surjective (ordinaryNamedColumns n m) :=
  fun y => ⟨fun i j => y j i,rfl⟩

/-- Both smoothness and independent first lifting are properties of the
same affine scalar spray. The statement does not assume a new jet
submersion or identify an arbitrary matrix with the actual firsts. -/
theorem affineOrdinaryComplexRank_projection_null
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (names : Fin m ↪ N) (c : M)
    (hdim : Module.finrank ℝ E = n) (hn : absoluteComplexRankThreshold C ≤ n)
    (hinv : (n+1).choose 2 ≤ m+C*n*(Nat.sqrt n+1)) :
    volume {t : Fin p → ℝ | ∃ x ∈ (extChartAt I c).target,
      ∃ P : Matrix (Fin n) (Fin n) ℂ, P ≠ 0 ∧ P.IsSymm ∧ P.rank ≤ 49*n/50 ∧
      ∀ i, complexCoordinateSquare P
        (fun a => affineIndependentFirstMatrix A coords f₀ b names c (t,x) a i) = 0} = 0 := by
  let e := extChartAt I c
  let G := affineGlobalChartJets A f₀ e.symm
  let L := independentFirstReadout b names
  let column := ordinaryNamedColumns n m
  let read := fun z : (Fin p → ℝ) × E => column (L (G (coords z.1,z.2)))
  have he := isOpen_extChartAt_target (I := I) c
  have hG := contDiffOn_affineGlobalChartJets A f₀ hf e.symm e.target he (contMDiffOn_extChartAt_symm c)
  have hren : ContDiff ℝ ∞ (fun z : (Fin p → ℝ) × E => (coords z.1,z.2)) :=
    (coords.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hsmooth : ContDiffOn ℝ ∞ read (univ ×ˢ e.target) :=
    column.contDiff.comp_contDiffOn (L.contDiff.comp_contDiffOn
      (hG.comp hren.contDiffOn (fun _ hz => ⟨mem_univ _,hz.2⟩)))
  apply absoluteComplexRank_projection_null hdim hn hinv e.target he read hsmooth
  intro t x hx
  have hd : DifferentiableAt ℝ G (coords t,x) := (hG.contDiffAt
    ((isOpen_univ.prod he).mem_nhds (show (coords t,x) ∈ univ ×ˢ e.target from
      ⟨mem_univ _,hx⟩))).differentiableAt (by simp)
  have hfix : HasFDerivAt (fun q : FiniteJetParameters A N => (q,x))
      (ContinuousLinearMap.inl ℝ (FiniteJetParameters A N) E) (coords t) :=
    hasFDerivAt_prodMk_left (coords t) x
  have hs : DifferentiableAt ℝ (G ∘ fun q : FiniteJetParameters A N => (q,x)) (coords t) :=
    hd.comp (coords t) hfix.differentiableAt
  have hls : DifferentiableAt ℝ (fun q : FiniteJetParameters A N => L (G (q,x))) (coords t) :=
    L.differentiableAt.comp (coords t) hs
  let slice := fun q : FiniteJetParameters A N => L (G (q,x))
  have honto := surjective_fderiv_independentAffineFirsts A f₀ hf b names c (e.symm x)
    (e.map_target hx) (coords t)
  change Function.Surjective (fderiv ℝ (fun q => L (G (q,e (e.symm x)))) (coords t)) at honto
  rw [e.right_inv hx] at honto
  have hchain := (column.hasFDerivAt.comp t
    (hls.hasFDerivAt.comp t coords.toContinuousLinearMap.hasFDerivAt)).fderiv
  change Function.Surjective (fderiv ℝ ((fun a => column a) ∘ (slice ∘ fun q => coords q)) t)
  rw [hchain]
  exact (ordinaryNamedColumns_surjective n m).comp (honto.comp coords.surjective)

/-- All true finite deletion lists and all centers of the same scalar
atlas are handled on one conull set. The list cardinalities may differ.
The absolute threshold depends only on their common inventory bound. -/
theorem ae_affineOrdinaryComplexRank {Deletion : Type*} [Countable Deletion]
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (count : Deletion → ℕ)
    (live : ∀ d, Fin (count d) ↪ N)
    (hdim : Module.finrank ℝ E = n) (hn : absoluteComplexRankThreshold C ≤ n)
    (hinv : ∀ d, (n+1).choose 2 ≤ count d+C*n*(Nat.sqrt n+1)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
      ∀ (c : A.centers) (x : E), x ∈ (extChartAt I (c : M)).target →
        ∀ d, ∀ P : Matrix (Fin n) (Fin n) ℂ, P ≠ 0 → P.IsSymm →
          (∀ i, complexCoordinateSquare P
            (fun a => affineIndependentFirstMatrix A coords f₀ b (live d) c (t,x) a i) = 0) →
          49*n/50 < P.rank := by
  let bad (c : A.centers) (d : Deletion) := {t : Fin p → ℝ |
    ∃ x ∈ (extChartAt I (c : M)).target, ∃ P : Matrix (Fin n) (Fin n) ℂ,
      P ≠ 0 ∧ P.IsSymm ∧ P.rank ≤ 49*n/50 ∧
      ∀ i, complexCoordinateSquare P
        (fun a => affineIndependentFirstMatrix A coords f₀ b (live d) c (t,x) a i) = 0}
  have hnull (c : A.centers) (d : Deletion) : volume (bad c d) = 0 :=
    affineOrdinaryComplexRank_projection_null A coords f₀ hf b (live d) c hdim hn (hinv d)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (measure_iUnion_null fun c => measure_iUnion_null (hnull c))] with t ht
  intro c x hx d P hP hs hzero
  apply lt_of_not_ge
  intro hr
  exact ht (mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨d,x,hx,P,hP,hs,hr,hzero⟩⟩)

/-- Choose the original affine parameters inside an already established
nonempty open inertia window. Independent ordinary ranks for all
prescribed omissions hold there for the same selected scalar fields. -/
theorem electAffineOrdinaryComplexRank {Deletion : Type*} [Countable Deletion]
    (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (count : Deletion → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (hdim : Module.finrank ℝ E = n) (hn : absoluteComplexRankThreshold C ≤ n)
    (hinv : ∀ d, (n+1).choose 2 ≤ count d+C*n*(Nat.sqrt n+1))
    (U : Set (FiniteJetParameters A N)) (hU : IsOpen U) (hne : U.Nonempty) :
    let coords := globalAtlasCoordinates (N := N) A
    ∃ t, coords t ∈ U ∧
      ∀ (c : A.centers) (x : E), x ∈ (extChartAt I (c : M)).target →
        ∀ d, ∀ P : Matrix (Fin n) (Fin n) ℂ, P ≠ 0 → P.IsSymm →
          (∀ i, complexCoordinateSquare P
            (fun a => affineIndependentFirstMatrix A coords f₀ b (live d) c (t,x) a i) = 0) →
          97*n/100 ≤ P.rank := by
  let coords := globalAtlasCoordinates (N := N) A
  have hae := ae_affineOrdinaryComplexRank A coords f₀ hf b count live hdim hn hinv
  have hopen : IsOpen (coords ⁻¹' U) := hU.preimage coords.continuous
  obtain ⟨u,hu⟩ := hne
  have hmem : (coords ⁻¹' U).Nonempty := ⟨coords.symm u,by simpa using hu⟩
  obtain ⟨t,ht,hgood⟩ :=
    ((frequently_ae_mem_iff.mpr (hopen.measure_pos volume hmem).ne').and_eventually hae).exists
  refine ⟨t,ht,?_⟩
  intro c x hx d P hP hs hzero
  have hr := hgood c x hx d P hP hs hzero
  omega

end ActualAffineFields

section SameMeasuredFields

variable {Site Color Name E H M : Type*} [Fintype Site] [Fintype Name]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Read the actual scalar first in the specified chart and frame. -/
def scalarChartFirst {n : ℕ} (g : M → Name → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (chart : E → M) (x : E) (i : Name) : Fin n → ℝ :=
  fun a => fderiv ℝ (fun y => g (chart y) i) x (b a)

/-- The same solved scalar, and therefore its entire chart derivative,
agrees with the raw scalar on every unassigned ordinary name. No small
perturbation or variable-rank openness argument is used. -/
theorem scalarChartFirst_measured_eq {n : ℕ}
    (L : MeasuringLayout Site Color Name) (η : Site → M → ℝ)
    (g Φ : M → Name → ℝ) (ε : ℝ)
    (hsolve : ∀ y, couplingOperator (L.operator η) (ε,y) (Φ y) = g y)
    (b : Module.Basis (Fin n) ℝ E) (chart : E → M) (x : E)
    (i : Name) (hi : L.slot i = none) :
    scalarChartFirst Φ b chart x i = scalarChartFirst g b chart x i := by
  have heq : (fun y : E => Φ (chart y) i) = fun y => g (chart y) i := by
    funext y
    exact L.solved_unassigned_row η (g (chart y)) (Φ (chart y)) ε (chart y) (hsolve (chart y)) i hi
  unfold scalarChartFirst
  rw [heq]

/-- Every actual held complex stress inherits the raw absolute rank
floor through the one measuring solution. The arbitrary marked base
only chooses which already tested chart, point, and deletion list to
read. The nonzero weights may vary with those marks. -/
theorem sameMeasuredComplexRankWindow [CompactSpace M] {n : ℕ}
    {Chart Deletion : Type*} (L : MeasuringLayout Site Color Name)
    (η : Site → M → ℝ) (g : M → Name → ℝ)
    (hη : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (η s))
    (hg : ContMDiff I 𝓘(ℝ, Name → ℝ) ∞ g)
    (b : Module.Basis (Fin n) ℝ E) (chart : Chart → E → M) (domain : Chart → Set E)
    (count : Deletion → ℕ) (live : ∀ d, Fin (count d) ↪ Name)
    (hlive : ∀ d i, L.slot (live d i) = none)
    (hraw : ∀ c x, x ∈ domain c → ∀ d, ∀ P : Matrix (Fin n) (Fin n) ℂ,
      P ≠ 0 → P.IsSymm →
      (∀ i, complexCoordinateSquare P (scalarChartFirst g b (chart c) x (live d i)) = 0) →
      97*n/100 ≤ P.rank) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (-δ) δ,
      let Φ := fun y => couplingInverse (L.operator η) (ε,y) (g y)
      ContMDiff I 𝓘(ℝ, Name → ℝ) ∞ Φ ∧
      (∀ y, couplingOperator (L.operator η) (ε,y) (Φ y) = g y) ∧
      ∀ c x, x ∈ domain c → ∀ d, ∀ P : Matrix (Fin n) (Fin n) ℂ,
        P ≠ 0 → P.IsSymm → ∀ weight : Fin (count d) → ℂ,
        (∀ i, weight i ≠ 0) →
        (∀ i, weight i * complexCoordinateSquare P
          (scalarChartFirst Φ b (chart c) x (live d i)) = 0) →
        97*n/100 ≤ P.rank := by
  obtain ⟨δ,hδ,hall⟩ := L.exists_solved_material η g hη hg
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨hsmooth,hsolve⟩ := hall ε hε
  refine ⟨hsmooth,hsolve,?_⟩
  intro c x hx d P hP hs weight hw hz
  apply hraw c x hx d P hP hs
  intro i
  have hzero := (mul_eq_zero.mp (hz i)).resolve_left (hw i)
  rwa [scalarChartFirst_measured_eq L η g _ ε hsolve b (chart c) x (live d i) (hlive d i)] at hzero

end SameMeasuredFields

section ElectedMeasuredFields

variable {n C : ℕ} {N E H M Site Color Deletion : Type*}
  [Fintype N] [Fintype Site] [Countable Deletion]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

/-- The complete absolute complex-rank producer for the actual solved
ordinary rows. The raw scalar tuple is selected first. Any later smooth
measuring layout preserving the selected ordinary names has one common
positive coupling interval carrying the very same rank bound. -/
theorem electAffineMeasuredComplexRank
    (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (count : Deletion → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (hdim : Module.finrank ℝ E = n) (hn : absoluteComplexRankThreshold C ≤ n)
    (hinv : ∀ d, (n+1).choose 2 ≤ count d+C*n*(Nat.sqrt n+1))
    (U : Set (FiniteJetParameters A N)) (hU : IsOpen U) (hne : U.Nonempty) :
    let coords := globalAtlasCoordinates (N := N) A
    ∃ t, coords t ∈ U ∧
      ∀ (L : MeasuringLayout Site Color N) (η : Site → M → ℝ),
        (∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (η s)) →
        (∀ d i, L.slot (live d i) = none) →
        let g := fun y i => affineGlobalField A f₀ (coords t) i y
        ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (-δ) δ,
          let Φ := fun y => couplingInverse (L.operator η) (ε,y) (g y)
          ContMDiff I 𝓘(ℝ, N → ℝ) ∞ Φ ∧
          (∀ y, couplingOperator (L.operator η) (ε,y) (Φ y) = g y) ∧
          ∀ (c : A.centers) (x : E), x ∈ (extChartAt I (c : M)).target →
            ∀ d, ∀ P : Matrix (Fin n) (Fin n) ℂ, P ≠ 0 → P.IsSymm →
              ∀ weight : Fin (count d) → ℂ, (∀ i, weight i ≠ 0) →
              (∀ i, weight i * complexCoordinateSquare P
                (scalarChartFirst Φ b (extChartAt I (c : M)).symm x (live d i)) = 0) →
              97*n/100 ≤ P.rank := by
  let coords := globalAtlasCoordinates (N := N) A
  obtain ⟨t,ht,hraw⟩ := electAffineOrdinaryComplexRank A f₀ hf b count live hdim hn hinv U hU hne
  refine ⟨t,ht,?_⟩
  intro L η hη hlive
  let g := fun y i => affineGlobalField A f₀ (coords t) i y
  have hg : ContMDiff I 𝓘(ℝ, N → ℝ) ∞ g := by
    apply contMDiff_pi_module_iff.mpr
    intro i
    exact (hf i).add (finiteJetField_contMDiff A (coords t) i)
  apply sameMeasuredComplexRankWindow L η g hη hg b
    (fun c : A.centers => (extChartAt I (c : M)).symm)
    (fun c : A.centers => (extChartAt I (c : M)).target) count live hlive
  intro c x hx d P hP hs hz
  apply hraw c x hx d P hP hs
  exact hz

end ElectedMeasuredFields

section IsolateReserve

/-- A symmetric rank-r projective chart uses at most nr coordinates.
The inequality includes the empty rank-zero chart. -/
theorem symmetricRankChart_le_rankTimesDimension {n r : ℕ} (hr : r ≤ n) :
    ((r+1).choose 2 - 1 + r*(n-r)) ≤ n*r := by
  have htri : 2*((r+1).choose 2 - 1) ≤ (r+1)*r := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel]
    omega
  have hrr : r ≤ r*r := Nat.le_mul_self r
  have hrect : r*(n-r)+r*r=r*n := by rw [← Nat.mul_add,Nat.sub_add_cancel hr]
  nlinarith

/-- The separate isolate reserve pays every nonzero rank at most S+2
before prefix ordinary rows are appended. A deleted name is charged to
the actual reserve count. -/
theorem complexIsolateReserve_fee {C n m : ℕ}
    (hn : max 36 (4*C+4) ≤ n)
    (hinv : 2*n*(Nat.sqrt n+1) ≤ m+C*(Nat.sqrt n+1)) :
    ∀ r ≤ Nat.sqrt n+3,
      n + ((r+1).choose 2 - 1 + r*(n-r)) < m := by
  have hn36 : 36 ≤ n := (le_max_left _ _).trans hn
  have hnC : 4*C+4 ≤ n := (le_max_right _ _).trans hn
  have hs : 6 ≤ Nat.sqrt n := Nat.le_sqrt.mpr hn36
  have hsquare := Nat.sqrt_le' n
  have hmul := Nat.mul_le_mul_left (Nat.sqrt n) hs
  have hR : Nat.sqrt n+3 ≤ n := by nlinarith
  have hS : 6 ≤ Nat.sqrt n+1 := by omega
  have hSix := Nat.mul_le_mul_left n hS
  have hC := Nat.mul_le_mul_right (Nat.sqrt n+1) hnC
  intro r hr
  have hdim := symmetricRankChart_le_rankTimesDimension (hr.trans hR)
  have hright := Nat.mul_le_mul_left n hr
  nlinarith

/-- The reserve exclusion is bought in the original real scalar
parameter space. Its nonzero members therefore have rank at least S+3,
which also holds for extensions of forms on material quotients. -/
theorem complexIsolateReserve_projection_null {p n m C : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X = n) (hn : max 36 (4*C+4) ≤ n)
    (hinv : 2*n*(Nat.sqrt n+1) ≤ m+C*(Nat.sqrt n+1))
    (O : Set X) (hO : IsOpen O) (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (hjet : ContDiffOn ℝ ∞ jet (univ ×ˢ O))
    (hsub : ∀ t x, x ∈ O → Function.Surjective (fderiv ℝ (fun a => jet (a,x)) t)) :
    volume {t : Fin p → ℝ | ∃ x ∈ O, ∃ P : Matrix (Fin n) (Fin n) ℂ,
      P ≠ 0 ∧ P.IsSymm ∧ P.rank ≤ Nat.sqrt n+3 ∧
      ∀ i, complexCoordinateSquare P (jet (t,x) i) = 0} = 0 := by
  apply lowComplexSymmetricRank_projection_null _ (by omega) O hO jet hjet hsub
  simpa only [hdim] using complexIsolateReserve_fee hn hinv

end IsolateReserve

end CriticalEmbedding.Coefficients
