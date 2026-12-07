import CriticalEmbedding.Coefficients.RawScoreElection
import CriticalEmbedding.Coefficients.SymmetricStressCharts
import CriticalEmbedding.Coefficients.Continuation.ActualJetIncidence
import CriticalEmbedding.Coefficients.Continuation.PhysicalCharacterReadings

/-! The raw C05 election on the finite chart-polynomial family of the
original scalar fields. A material stress uses exactly the unordered
symmetric coordinates. Optional rows are computed from integer characters
of the nominated slow potentials of the same tuple. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set MeasureTheory Manifold Continuation CriticalEmbedding.Incidence
open scoped ContDiff BigOperators Classical AtlasParameterInstances

/-- The coordinate count includes each unordered pair, with its diagonal. -/
def stressCoordinateIndex (n : ℕ) : Sym2 (Fin n) ≃ Fin ((n+1).choose 2) :=
  Fintype.equivOfCardEq (by rw [Sym2.card, Fintype.card_fin, Fintype.card_fin])

theorem stressCoordinateCount (n : ℕ) : (n+1).choose 2 = CriticalEmbedding.criticalDim n := by
  simp [Nat.choose_two_right, CriticalEmbedding.criticalDim, Nat.mul_comm]

theorem stressHeldCount {n : ℕ} (hn : 0 < n) :
    (n+1).choose 2 + 1 = (n-1).choose 2 + 2*n := by
  cases n with
  | zero => omega
  | succ k =>
    have h₁ : (k+1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
    have h₂ : (k+1+1).choose 2 = (k+1).choose 1 + (k+1).choose 2 := Nat.choose_succ_succ (k+1) 1
    simp only [Nat.choose_one_right] at h₁ h₂
    change (k+1+1).choose 2 + 1 = k.choose 2 + 2*(k+1)
    omega

def materialStressEntries (n : ℕ) :
    (Fin ((n+1).choose 2) → ℝ) →L[ℝ] RectBlock n n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (stressCoordinateIndex n (Sym2.mk i j))

/-- Every symmetric witness is read as its actual bilinear form. -/
def materialStress (n : ℕ) :
    (Fin ((n+1).choose 2) → ℝ) →L[ℝ] OrdinaryBilinearForm (Fin n → ℝ) :=
  (coordinateStress n).comp (materialStressEntries n)

theorem materialStress_injective (n : ℕ) : Function.Injective (materialStress n) := by
  intro x y h
  have he := coordinateStress_injective n h
  funext k
  obtain ⟨t, rfl⟩ := (stressCoordinateIndex n).surjective k
  exact Sym2.ind (fun i j => congrFun (congrFun he i) j) t

theorem materialStress_symm {n : ℕ} (v : Fin ((n+1).choose 2) → ℝ) (a b : Fin n → ℝ) :
    materialStress n v a b = materialStress n v b a :=
  coordinateStress_symm _ (symPivot_symm (fun t => v (stressCoordinateIndex n t))) a b

theorem materialStress_represents {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    ∃ v : Fin ((n+1).choose 2) → ℝ, materialStress n v = coordinateStress n A := by
  let v := fun j => symmetricEntries A hA ((stressCoordinateIndex n).symm j)
  refine ⟨v, congrArg (coordinateStress n) ?_⟩
  funext i j
  change symmetricEntries A hA ((stressCoordinateIndex n).symm (stressCoordinateIndex n (Sym2.mk i j))) = A i j
  rw [Equiv.symm_apply_apply]
  rfl

/-- Entries of the optional square as a linear functional on the exact
symmetric witness coordinates. Off-diagonal evaluations retain both terms. -/
def materialSquareRow {n : ℕ} (a : Fin n → ℝ) : Fin ((n+1).choose 2) → ℝ :=
  fun i => materialStress n (Pi.single i 1) a a

theorem materialSquareRow_apply {n : ℕ} (a : Fin n → ℝ) (v : Fin ((n+1).choose 2) → ℝ) :
    dotProduct (materialSquareRow a) v = materialStress n v a a := by
  classical
  have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = ∑ i, materialStress n (v i • Pi.single i 1) a a := by
      apply Finset.sum_congr rfl
      intro i _
      simp [materialSquareRow, smul_eq_mul, mul_comm]
    _ = materialStress n (∑ i, v i • Pi.single i 1) a a := by
      simp only [map_sum, ContinuousLinearMap.sum_apply, Finset.sum_apply]
    _ = _ := by rw [hv]

section TrueJets

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]

/-- Take both the scalar value and all first derivatives in one material
basis. No direction is duplicated when passing to the symmetric witnesses. -/
def materialJetCoordinates {n : ℕ} (b : Module.Basis (Fin n) ℝ E) :
    (N → ℝ × (E →L[ℝ] ℝ)) →L[ℝ] (N → ℝ × (Fin n → ℝ)) :=
  ContinuousLinearMap.pi fun i =>
    ((ContinuousLinearMap.fst ℝ ℝ (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.proj i)).prod
      (ContinuousLinearMap.pi fun j => (ContinuousLinearMap.apply ℝ ℝ (b j)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.proj i)))

theorem materialJetCoordinates_surjective {n : ℕ} (b : Module.Basis (Fin n) ℝ E) :
    Function.Surjective (materialJetCoordinates (N := N) b) := by
  intro z
  refine ⟨(fun i => ((z i).1, (b.constr ℝ (z i).2).toContinuousLinearMap)), ?_⟩
  funext i
  change ((z i).1, fun j => (b.constr ℝ (z i).2) (b j)) = z i
  exact Prod.ext rfl (funext fun j => b.constr_basis ℝ (z i).2 j)

def affineMaterialReadings {n p : ℕ} (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (b : Module.Basis (Fin n) ℝ E) (c : M) (z : (Fin p → ℝ) × E) : N → ℝ × (Fin n → ℝ) :=
  materialJetCoordinates b (markedAffineAtlasJets A coords f₀ c id z)

/-- Joint chart smoothness and the original-parameter submersion for every
material chart. The affine offset is the nominated pre-existing tuple. -/
theorem affineMaterialReadings_regular {n p : ℕ} (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (c : M) :
    let U := (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I c).target
    ContDiffOn ℝ ∞ (affineMaterialReadings A coords f₀ b c) U ∧
      ∀ z ∈ U, Function.Surjective (fderiv ℝ
        (fun t => affineMaterialReadings A coords f₀ b c (t,z.2)) z.1) := by
  let e := extChartAt I c
  let G := affineGlobalChartJets A f₀ e.symm
  let read := materialJetCoordinates (N := N) b
  let ren (z : (Fin p → ℝ) × E) := (coords z.1,z.2)
  have hopen := isOpen_extChartAt_target (I := I) c
  have hG := contDiffOn_affineGlobalChartJets A f₀ hf e.symm e.target hopen (contMDiffOn_extChartAt_symm c)
  have hren : ContDiff ℝ ∞ ren := (coords.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨read.contDiff.comp_contDiffOn (hG.comp hren.contDiffOn (fun _ hz => ⟨mem_univ _, hz.2⟩)), ?_⟩
  rintro ⟨p,x⟩ hp
  have hd : DifferentiableAt ℝ G (coords p,x) :=
    (hG.contDiffAt ((isOpen_univ.prod hopen).mem_nhds ⟨mem_univ _, hp.2⟩)).differentiableAt (by simp)
  let g := fun t : FiniteJetParameters A N => G (t,x)
  have hg : DifferentiableAt ℝ g (coords p) := by
    change DifferentiableAt ℝ (G ∘ (fun t : FiniteJetParameters A N => (t,x))) (coords p)
    exact hd.comp (coords p) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (coords p) x).differentiableAt
  have hsur := surjective_fderiv_affineGlobalChartJets A f₀ hf c (e.symm x) (e.map_target hp.2) (coords p)
  change Function.Surjective (fderiv ℝ (fun t => G (t,e (e.symm x))) (coords p)) at hsur
  rw [e.right_inv hp.2] at hsur
  change Function.Surjective (fderiv ℝ ((fun u => read u) ∘ (g ∘ fun t => coords t)) p)
  rw [(read.hasFDerivAt.comp p (hg.hasFDerivAt.comp p coords.toContinuousLinearMap.hasFDerivAt)).fderiv]
  exact (materialJetCoordinates_surjective b).comp (hsur.comp coords.surjective)

end TrueJets

section IntegerCharacters

variable {K R L : Type*} [Fintype K] [Fintype R] [Fintype L] {n : ℕ}

/-- A character first is the fixed integer combination of the derivatives
of the original slow potentials. Thus different labels may share slots. -/
def characterJetFirst (a : R → ℤ) (reg : R → K) :
    (K → ℝ × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
  ∑ j, (a j : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
    (ContinuousLinearMap.proj (reg j)))

theorem characterJetFirst_apply (a : R → ℤ) (reg : R → K)
    (jets : K → ℝ × (Fin n → ℝ)) (i : Fin n) :
    characterJetFirst a reg jets i = ∑ j, (a j : ℝ) * (jets (reg j)).2 i := by
  simp [characterJetFirst, ContinuousLinearMap.sum_apply, Finset.sum_apply, smul_eq_mul]

def optionalCharacterRows (A : Matrix L R ℤ) (reg : R → K) (jets : K → ℝ × (Fin n → ℝ)) :
    L → Fin ((n+1).choose 2) → ℝ :=
  fun i => materialSquareRow (characterJetFirst (A i) reg jets)

theorem contDiff_optionalCharacterRows (A : Matrix L R ℤ) (reg : R → K) :
    ContDiff ℝ ∞ (optionalCharacterRows (n := n) A reg) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro k
  let α := characterJetFirst (n := n) (A i) reg
  change ContDiff ℝ ∞ (fun z => materialStress n (Pi.single k 1) (α z) (α z))
  exact (contDiff_const.clm_apply α.contDiff).clm_apply α.contDiff

private def integerValueRead (a : R → ℤ) : (R → ℝ) →L[ℝ] ℝ :=
  ∑ j, (a j : ℝ) • ContinuousLinearMap.proj j

private theorem integerValueRead_eq (a : R → ℤ) (v : R → ℝ) :
    integerValueRead a v = dotProduct (fun j => (a j : ℝ)) v := by
  simp [integerValueRead, dotProduct, ContinuousLinearMap.sum_apply, smul_eq_mul]

/-- In a genuine material chart the combined character covector is the
derivative of the single scalar lift. No pointwise choice of independent
firsts appears in this identity. -/
theorem fderiv_character_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : R → ℤ) (reg : R → K) (f : K → E → ℝ) (x : E)
    (b : Module.Basis (Fin n) ℝ E) (hf : ∀ j, DifferentiableAt ℝ (f j) x) (i : Fin n) :
    fderiv ℝ (fun y => dotProduct (fun j => (a j : ℝ)) (fun j => f (reg j) y)) x (b i) =
      characterJetFirst a reg (fun j => (f j x, fun l => fderiv ℝ (f j) x (b l))) i := by
  let Φ := fun y j => f (reg j) y
  let D : E →L[ℝ] (R → ℝ) := ContinuousLinearMap.pi (fun j => fderiv ℝ (f (reg j)) x)
  have hD : HasFDerivAt Φ D x := hasFDerivAt_pi.mpr (fun j => (hf (reg j)).hasFDerivAt)
  have heq : (fun y => dotProduct (fun j => (a j : ℝ)) (fun j => f (reg j) y)) =
      (fun y => integerValueRead a (Φ y)) := funext fun y => (integerValueRead_eq a _).symm
  rw [heq]
  calc
    _ = integerValueRead a (D (b i)) :=
      DFunLike.congr_fun ((integerValueRead a).hasFDerivAt.comp x hD).fderiv (b i)
    _ = _ := by rw [integerValueRead_eq, characterJetFirst_apply]; rfl

end IntegerCharacters

section MaterialChart

variable {E H M N K R L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [Fintype N] [Fintype K] [Fintype R] [Fintype L] {n p q : ℕ}

/-- Exact score of the lift at the undivided (material) scale. The chart
is the actual material chart, and the common perturbation is used in all
the slow scalar fields. -/
theorem affine_optionalCharacterRows_eq_square
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (c : M) (protectedNames : Finset (Fin q))
    (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (chars : Matrix L R ℤ) (reg : R → K) (t : Fin p → ℝ) (x : E)
    (hx : x ∈ (extChartAt I c).target) (i : L) (v : Fin ((n+1).choose 2) → ℝ) :
    let e := extChartAt I c
    let jets := specialJetReadout names (affineMaterialReadings A coords f₀ b c (t,x))
    let scalar := fun y => dotProduct (fun j => (chars i j : ℝ))
      (fun j => affineGlobalField A f₀ (coords t) (names (Sum.inl (reg j))) (e.symm y))
    let first := fun a => fderiv ℝ scalar x (b a)
    dotProduct (optionalCharacterRows chars reg jets i) v = materialStress n v first first := by
  let e := extChartAt I c
  let f (j : K) := affineGlobalField A f₀ (coords t) (names (Sum.inl j)) ∘ e.symm
  let jets := specialJetReadout names (affineMaterialReadings A coords f₀ b c (t,x))
  have hf' (j : K) : DifferentiableAt ℝ (f j) x := by
    have hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ (affineGlobalField A f₀ (coords t) (names (Sum.inl j))) :=
      (hf _).add (finiteJetField_contMDiff A (coords t) _)
    exact (((hs.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn).contDiffAt
      ((isOpen_extChartAt_target (I := I) c).mem_nhds hx)).differentiableAt (by simp)
  have heq : characterJetFirst (chars i) reg jets = fun a => fderiv ℝ
      (fun y => dotProduct (fun j => (chars i j : ℝ)) (fun j => f (reg j) y)) x (b a) :=
    funext fun a => (fderiv_character_first (chars i) reg f x b hf' a).symm
  exact (materialSquareRow_apply _ v).trans (congrArg (fun β => materialStress n v β β) heq)

end MaterialChart

section CommonElection

variable {E H M N K R L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [Fintype N] [Fintype K] [Fintype R] [Fintype L] {n p q : ℕ}

/-- The sparse C01 test on the actual affine jets at this one perturbation.
The fixed list is tested against all permitted erasures, with the matrix of
precisely the old and integer-character scores. -/
def AffineChartSparseTest (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (b : Module.Basis (Fin n) ℝ E) (c : M) (protectedNames : Finset (Fin q))
    (names : K ⊕ OrdinaryScoreName protectedNames ↪ N) (chars : Matrix L R ℤ) (reg : R → K)
    (old : E × (K → ℝ × (Fin n → ℝ)) → Fin q → Fin ((n+1).choose 2) → ℝ)
    (v Δ maxErased : ℕ) (t : Fin p → ℝ) : Prop :=
  ∀ x : (extChartAt I c).target, ∀ e : Finset (Fin q), e.card ≤ maxErased →
    ∀ s : Finset L, s.card = (123*n + 39)/40 →
      let jets := specialJetReadout names (affineMaterialReadings A coords f₀ b c (t,x.val))
      SparseSpecialSynthesis (Matrix.of (retainedSpecialScoreTable protectedNames e s
        (old (x.val,jets)) (optionalCharacterRows chars reg jets))) v Δ

/-- The chart test after election, directly on the coordinate domain of
the true material manifold and the same old/ordinary and optional arrays. -/
def AffineChartRawDeletion (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (b : Module.Basis (Fin n) ℝ E) (c : M) (protectedNames : Finset (Fin q))
    (names : K ⊕ OrdinaryScoreName protectedNames ↪ N) (chars : Matrix L R ℤ) (reg : R → K)
    (old : E × (K → ℝ × (Fin n → ℝ)) → Fin q → Fin ((n+1).choose 2) → ℝ)
    (maxErased : ℕ) (t : Fin p → ℝ) : Prop :=
  let jet (x : E) := affineMaterialReadings A coords f₀ b c (t,x)
  let spec (x : E) := specialJetReadout names (jet x)
  RawDeletionExclusion (M := (extChartAt I c).target)
    (fun x => actualRawHeldScore protectedNames names (materialStress n) (jet x.val) (old (x.val,spec x.val)))
    (fun x i w => dotProduct (optionalCharacterRows chars reg (spec x.val) i) w) maxErased ((123*n+39)/40)

/-- Almost every parameter of the actual global finite affine family
passes the raw test simultaneously in *all* its material charts whenever
the earlier sparse fixed-plane tests hold there. No chart-specific
parameters, dimension estimates or abstract regular-jet assumptions enter
the chart outputs. -/
theorem ae_affineAtlasRawDeletion {C v Δ maxErased : ℕ}
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (b : Module.Basis (Fin n) ℝ E) (protectedNames : Finset (Fin q))
    (names : K ⊕ OrdinaryScoreName protectedNames ↪ N) (chars : Matrix L R ℤ) (reg : R → K)
    (old : A.centers → E × (K → ℝ × (Fin n → ℝ)) → Fin q → Fin ((n+1).choose 2) → ℝ)
    (O : A.centers → Set (E × (K → ℝ × (Fin n → ℝ)))) (hO : ∀ c, IsOpen (O c))
    (hold : ∀ c, ContDiffOn ℝ ∞ (old c) (O c))
    (hdom : ∀ (c : A.centers) (t : Fin p → ℝ) (x : E), x ∈ (extChartAt I c.val).target →
      (x, specialJetReadout names (affineMaterialReadings A coords f₀ b c.val (t,x))) ∈ O c)
    (hq : q = (n-1).choose 2) (htail : 6400 * (C+1) ≤ n)
    (hloss : (maxErased + 2*(Δ+1))^2 ≤ C*n) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ c : A.centers,
      AffineChartSparseTest A coords f₀ b c.val protectedNames names chars reg (old c) v Δ maxErased t →
      AffineChartRawDeletion A coords f₀ b c.val protectedNames names chars reg (old c) maxErased t := by
  have hdim : Module.finrank ℝ E = n := by
    simpa only [Module.finrank_fin_fun] using b.equivFun.finrank_eq
  have hinventory : (n+1).choose 2 + 1 = q + 2 * Module.finrank ℝ E := by
    rw [hq, hdim]
    exact stressHeldCount (by omega)
  apply ae_all_iff.mpr
  intro c
  let e := extChartAt I c.val
  let U := (univ : Set (Fin p → ℝ)) ×ˢ e.target
  let raw := affineMaterialReadings A coords f₀ b c.val
  have hreg := affineMaterialReadings_regular A coords f₀ hf b c.val
  have hopt : ContDiffOn ℝ ∞ (fun z : E × (K → ℝ × (Fin n → ℝ)) =>
      optionalCharacterRows chars reg z.2) (O c) :=
    ((contDiff_optionalCharacterRows chars reg).comp contDiff_snd).contDiffOn
  have hchosen := ae_rawDeletionExclusion_of_sparse_special (v := v) (Δ := Δ)
    (Pi.basisFun ℝ (Fin n)) protectedNames names (materialStress n) (materialStress_injective n)
    (fun _ => materialStress_symm _) raw (old c) _ U
    (isOpen_univ.prod (isOpen_extChartAt_target (I := I) c.val)) hreg.1
    (O c) (hO c) (hold c) hopt (fun z hz => hdom c z.1 z.2 hz.2) hreg.2 maxErased
    (by simpa only [hdim] using htail) hinventory (by simpa only [hdim] using hloss)
  filter_upwards [hchosen] with t h
  intro hspecial
  have hraw := h (by
    intro x erased he s hs
    exact hspecial ⟨x.val,x.property.2⟩ erased he s (by simpa only [hdim] using hs))
  intro x erased he s hs w ho hr
  exact hraw ⟨x.val, ⟨mem_univ _, x.property⟩⟩ erased he s
    (by simpa only [hdim] using hs) w ho hr

/-- Elect one actual global tuple in any prescribed positive-measure
parameter region where the upstream sparse exclusion holds almost
everywhere. The same tuple gives the local raw tests and the true
optional covectors throughout the atlas. This formulation also applies
when the material manifold or the chart-center type is empty. -/
theorem exists_material_raw_election {C v Δ maxErased : ℕ}
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (b : Module.Basis (Fin n) ℝ E) (protectedNames : Finset (Fin q))
    (names : K ⊕ OrdinaryScoreName protectedNames ↪ N) (chars : Matrix L R ℤ) (reg : R → K)
    (old : A.centers → E × (K → ℝ × (Fin n → ℝ)) → Fin q → Fin ((n+1).choose 2) → ℝ)
    (O : A.centers → Set (E × (K → ℝ × (Fin n → ℝ)))) (hO : ∀ c, IsOpen (O c))
    (hold : ∀ c, ContDiffOn ℝ ∞ (old c) (O c))
    (hdom : ∀ (c : A.centers) (t : Fin p → ℝ) (x : E), x ∈ (extChartAt I c.val).target →
      (x, specialJetReadout names (affineMaterialReadings A coords f₀ b c.val (t,x))) ∈ O c)
    (hq : q = (n-1).choose 2) (htail : 6400 * (C+1) ≤ n)
    (hloss : (maxErased + 2*(Δ+1))^2 ≤ C*n)
    (region : Set (Fin p → ℝ)) (hregion : 0 < volume region)
    (hprior : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), t ∈ region → ∀ c : A.centers,
      AffineChartSparseTest A coords f₀ b c.val protectedNames names chars reg (old c) v Δ maxErased t) :
    ∃ t ∈ region,
      (∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (affineGlobalField A f₀ (coords t) j)) ∧
      (∀ c : A.centers, AffineChartRawDeletion A coords f₀ b c.val protectedNames names
        chars reg (old c) maxErased t) ∧
      ∀ (c : A.centers) (x : E), x ∈ (extChartAt I c.val).target → ∀ i : L,
        let e := extChartAt I c.val
        let jets := specialJetReadout names (affineMaterialReadings A coords f₀ b c.val (t,x))
        let scalar := fun y => dotProduct (fun j => (chars i j : ℝ))
          (fun j => affineGlobalField A f₀ (coords t) (names (Sum.inl (reg j))) (e.symm y))
        let first := fun a => fderiv ℝ scalar x (b a)
        ∀ w, dotProduct (optionalCharacterRows chars reg jets i) w = materialStress n w first first := by
  have hraw := ae_affineAtlasRawDeletion (v := v) A coords f₀ hf b protectedNames names chars reg
    old O hO hold hdom hq htail hloss
  obtain ⟨t, ht, hg⟩ := ((frequently_ae_mem_iff.mpr hregion.ne').and_eventually (hprior.and hraw)).exists
  refine ⟨t, ht, (fun j => (hf j).add (finiteJetField_contMDiff A (coords t) j)),
    (fun c => hg.2 c (hg.1 ht c)), ?_⟩
  intro c x hx i
  exact fun w => affine_optionalCharacterRows_eq_square A coords f₀ hf b c.val protectedNames names chars reg t x hx i w

end CommonElection

end CriticalEmbedding.Coefficients
