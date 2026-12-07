import CriticalEmbedding.Endpoint.FixedDimension
import CriticalEmbedding.Coefficients.RawScoreElection

/-!
# A common material scalar parameter for ranks, inertia and raw scores

The rank and inertia tests in lines 1246–1288 and 1322–1325 and the raw
deletion test at lines 1393–1434 use the same affine perturbation.  We use
the null projections for the ordinary inertia rows before passing to a
selected parameter.  The raw input on each chart is the actual value and
first derivative of every scalar in that very perturbation.

The size of the special and optional relation space is charged on the
matrix of the actual score rows.  The fixed-plane sparse relation theorem
for those rows is an antecedent in the raw implication.  Neither the old
score family nor its derivative is varied freely in taking this election.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Set MeasureTheory Manifold Matrix Module Coefficients Coefficients.Continuation Incidence
open scoped ContDiff Topology BigOperators Classical AtlasParameterInstances

section Inertia

variable {p n : ℕ} {E H M N D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [Fintype N] [Countable D]

/-- All ordinary reserves exclude low polar rank almost everywhere in the
original parameter space.  The test on each cotangent space uses the
matrix of the same nonzero quadratic form, including its exact rank. -/
theorem ae_materialOrdinaryPolarRank
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (hdim : Module.finrank ℝ E = n)
    (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (hn : fixedDimensionThreshold ≤ n)
    (hinv : ∀ d, verticalSlotCount n ≤ count d + inertiaBatchSlots n + 13579 * (n * ceilSqrt n)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (x : M) (d : D)
      (Q : QuadraticForm ℝ (TangentSpace I x →L[ℝ] ℝ)), Q ≠ 0 →
      (∀ i, Q (mvfderiv I (affineGlobalField A f₀ (coords t) (live d i)) x) = 0) →
      inertiaRankCutoff n < Module.finrank ℝ Q.polarBilin.range := by
  let bad (c : A.centers) (d : D) := {t : Fin p → ℝ | ∃ y ∈ (extChartAt I (c : M)).target,
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P ≠ 0 ∧ P.IsSymm ∧ P.rank ≤ 7*n/25 ∧
      ∀ i, let α := fun a => affineIndependentFirstMatrix A coords f₀ b (live d) c (t,y) a i
           coordinateStress n P α α = 0}
  have hlarge := (fixedDimensionThreshold_covers hn).1
  have hnull (c : A.centers) (d : D) : volume (bad c d) = 0 :=
    affineOrdinaryInertia_projection_null A coords f₀ hf b (live d) c
      (by omega) hdim (fixed_ordinary_rank_inventory hn (hinv d))
  have havoid := measure_eq_zero_iff_ae_notMem.mp
    (measure_iUnion_null fun c => measure_iUnion_null (hnull c))
  filter_upwards [havoid] with t ht
  intro x d Q hQ hord
  obtain ⟨c, hc, _⟩ := A.covers x
  let e := extChartAt I (c : M)
  obtain ⟨P, hP, hsym, hr, hread⟩ := materialPolarWitness (I := I) (M := M) b (c : M) x hc Q hQ
  rw [← hr]
  apply lt_of_not_ge
  intro hlow
  apply ht
  refine mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨d, e x, e.map_source hc, P, hP, hsym, hlow, ?_⟩⟩
  intro i
  let g := affineGlobalField A f₀ (coords t) (live d i)
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ g := (hf _).add (finiteJetField_contMDiff A _ _)
  have he := hread g (hs.mdifferentiableAt (by simp))
  dsimp only at he
  rw [show Q (mvfderiv I g x) = 0 from hord i, mul_zero] at he
  exact he

/-- The joint span uses the floor square root while the named inventories
use the ceiling square root.  This direction lets the index test use
the literal fixed dimension threshold. -/
theorem natSqrt_le_ceilSqrt (n : ℕ) : Nat.sqrt n ≤ ceilSqrt n := by
  calc
    _ ≤ Nat.sqrt (ceilSqrt n ^ 2) := Nat.sqrt_le_sqrt (dimension_le_ceilSqrt_sq n)
    _ = _ := by simp [pow_two]

/-- Apply the dimension-only index estimate to the actual two colored
lists, with the actual active names removed.  This statement needs no
additional, existential inertia threshold. -/
theorem indices_on_fixed_tail_of_material_rows {V Site : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (hn : fixedDimensionThreshold ≤ n) (hdim : Module.finrank ℝ V = n)
    (Q : QuadraticForm ℝ V) (color : Fin (2*(n/2)) → Bool) (first : Fin (2*(n/2)) → V)
    (active : Finset Site) (name : Site → Finset (Fin (2*(n/2))))
    (siteColor : Site → Fin (fundedColors n)) (hcolor : Set.InjOn siteColor (↑active : Set Site))
    (hsize : ∀ a ∈ active.image name, a.card ≤ 2)
    (hjoint : 2*(n/2) ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range first)) + Nat.sqrt n)
    (hrank : inertiaRankCutoff n < Module.finrank ℝ Q.polarBilin.range)
    (hsingle : ∀ i, ({i} : Finset _) ∉ active.image name → Q (first i) = 0)
    (hpair : ∀ i j, i ≠ j → color i = color j → ({i,j} : Finset _) ∉ active.image name →
      Q (first i + first j) = 0) : n/8 ≤ sigPos Q ∧ n/8 ≤ sigNeg Q := by
  have hcard := activeTargetCount_le (fixedAbsoluteDimensionNumerics hn).positive active name siteColor hcolor
  have ⟨hp, hm⟩ := erasedBatches_rank_and_inertia Q color first (active.image name) hsize hsingle hpair
  rw [hdim] at hp hm
  have hsqrt := natSqrt_le_ceilSqrt n
  apply fixed_measured_inertia_indices hn hrank <;> omega

/-- Intrinsic joint and basic first spans and the inertia assertion for
every named deletion of the same material family. -/
structure MaterialRankInertia {n : ℕ} {Site : Type*}
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (g : N → M → ℝ)
    (joint : Fin (2*(n/2)) ↪ N) (basic : Fin (n/20) ↪ N) (color : Fin (2*(n/2)) → Bool)
    (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (active : D → Finset Site) (name : Site → Finset (Fin (2*(n/2)))) : Prop where
  jointSpan : ∀ x : M, 2*(n/2) ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
    mvfderiv I (g (joint i)) x)) + Nat.sqrt n
  basicSpan : ∀ x : M, n/20 - 1 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
    mvfderiv I (g (basic i)) x))
  ordinaryRank : ∀ (x : M) (d : D) (Q : QuadraticForm ℝ (TangentSpace I x →L[ℝ] ℝ)), Q ≠ 0 →
    (∀ i, Q (mvfderiv I (g (live d i)) x) = 0) → inertiaRankCutoff n < Module.finrank ℝ Q.polarBilin.range
  indices : ∀ (x : M) (d : D) (Q : QuadraticForm ℝ (TangentSpace I x →L[ℝ] ℝ)), Q ≠ 0 →
    let first := fun i => mvfderiv I (g (joint i)) x
    (∀ i, Q (mvfderiv I (g (live d i)) x) = 0) →
    (∀ i, ({i} : Finset _) ∉ (active d).image name → Q (first i) = 0) →
    (∀ i j, i ≠ j → color i = color j → ({i,j} : Finset _) ∉ (active d).image name →
      Q (first i + first j) = 0) → n/8 ≤ sigPos Q ∧ n/8 ≤ sigNeg Q

theorem ae_materialRankInertia {Site : Type*} (hn : fixedDimensionThreshold ≤ n)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (hdim : Module.finrank ℝ E = n)
    (joint : Fin (2*(n/2)) ↪ N) (basic : Fin (n/20) ↪ N) (color : Fin (2*(n/2)) → Bool)
    (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (active : D → Finset Site) (name : Site → Finset (Fin (2*(n/2))))
    (siteColor : Site → Fin (fundedColors n)) (hcolor : ∀ d, Set.InjOn siteColor (↑(active d) : Set Site))
    (hinv : ∀ d, verticalSlotCount n ≤ count d + inertiaBatchSlots n + 13579*(n*ceilSqrt n))
    (hsize : ∀ d a, a ∈ (active d).image name → a.card ≤ 2) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), MaterialRankInertia I (affineGlobalField A f₀ (coords t))
      joint basic color count live active name := by
  filter_upwards [ae_jointInertiaFirstSpan A coords f₀ hf b hdim joint,
    ae_basicFirstSpan A coords f₀ hf b hdim basic,
    ae_materialOrdinaryPolarRank A coords f₀ hf b hdim count live hn hinv] with t hj hb hr
  refine ⟨hj, hb, hr, ?_⟩
  dsimp only
  intro x d Q hQ hord hsingle hpair
  obtain ⟨c, hc, _⟩ := A.covers x
  obtain ⟨D₁, _⟩ := isInvertible_mfderiv_extChartAt hc
  let T := D₁.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I (c : M) x))
  have hV : Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ) = n :=
    (cotangentFrameCoordinates T b).finrank_eq.trans (by simp)
  exact indices_on_fixed_tail_of_material_rows hn hV Q color _ (active d) name siteColor (hcolor d)
    (hsize d) (hj x) (hr x d Q hQ hord) hsingle hpair

end Inertia

section RawCharts

/-- A local score formula may use a moving open set of special jets. Its
ordinary rows are fixed by the global scalar family. The fields here
describe the old special and optional score recipes on admissible inputs. -/
structure MaterialScoreChart (n : ℕ) (E K L : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype K] [Fintype L] where
  pack : (Fin (criticalDim n) → ℝ) →L[ℝ] OrdinaryBilinearForm (E →L[ℝ] ℝ)
  injective : Function.Injective pack
  symmetric : ∀ v u w, pack v u w = pack v w u
  domain : Set (E × (K → ℝ × (E →L[ℝ] ℝ)))
  open_domain : IsOpen domain
  old : E × (K → ℝ × (E →L[ℝ] ℝ)) → Fin (verticalSlotCount n) → Fin (criticalDim n) → ℝ
  optional : E × (K → ℝ × (E →L[ℝ] ℝ)) → L → Fin (criticalDim n) → ℝ
  old_smooth : ContDiffOn ℝ ∞ old domain
  optional_smooth : ContDiffOn ℝ ∞ optional domain

variable {p n : ℕ} {E H M N K L : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [Fintype N] [Fintype K] [Fintype L]

/-- Read all actual chart jets after the single change of coordinates on
the parameter. The host coordinate is left untouched. -/
def materialScoreJets (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (c : M) (z : (Fin p → ℝ) × E) : N → ℝ × (E →L[ℝ] ℝ) :=
  affineGlobalChartJets A f₀ (extChartAt I c).symm (coords z.1, z.2)

theorem materialScoreJets_smooth (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (c : M) :
    ContDiffOn ℝ ∞ (materialScoreJets A coords f₀ c) (univ ×ˢ (extChartAt I c).target) := by
  let e := extChartAt I c
  have hd := contDiffOn_affineGlobalChartJets A f₀ hf e.symm e.target
    (isOpen_extChartAt_target (I := I) c) (contMDiffOn_extChartAt_symm c)
  have hren : ContDiff ℝ ∞ (fun z : (Fin p → ℝ) × E => (coords z.1,z.2)) :=
    (coords.contDiff.comp contDiff_fst).prodMk contDiff_snd
  exact hd.comp hren.contDiffOn (fun _ hz => ⟨mem_univ _, hz.2⟩)

/-- The derivative with respect to the one global parameter moves full
values and covectors of all named inputs freely at the material chart
point. No separate raw submersion is assumed for the score test. -/
theorem materialScoreJets_submersive (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (c : M) (t : Fin p → ℝ) (y : E) (hy : y ∈ (extChartAt I c).target) :
    Function.Surjective (fderiv ℝ (fun a => materialScoreJets A coords f₀ c (a,y)) t) := by
  let e := extChartAt I c
  let G := affineGlobalChartJets A f₀ e.symm
  have ho := isOpen_extChartAt_target (I := I) c
  have hG := contDiffOn_affineGlobalChartJets A f₀ hf e.symm e.target ho (contMDiffOn_extChartAt_symm c)
  have hd : DifferentiableAt ℝ G (coords t,y) :=
    (hG.contDiffAt ((isOpen_univ.prod ho).mem_nhds
      (show (coords t, y) ∈ univ ×ˢ e.target from ⟨mem_univ _, hy⟩))).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun q : FiniteJetParameters A N => G (q,y)) (coords t) := by
    change DifferentiableAt ℝ (G ∘ fun q => (q,y)) (coords t)
    exact hd.comp (coords t) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (coords t) y).differentiableAt
  have honto := surjective_fderiv_affineGlobalChartJets A f₀ hf c (e.symm y) (e.map_target hy) (coords t)
  change Function.Surjective (fderiv ℝ (fun q => G (q,e (e.symm y))) (coords t)) at honto
  rw [e.right_inv hy] at honto
  change Function.Surjective (fderiv ℝ ((fun q => G (q,y)) ∘ fun a => coords a) t)
  rw [(hs.hasFDerivAt.comp t coords.toContinuousLinearMap.hasFDerivAt).fderiv]
  exact honto.comp coords.surjective

/-- The two components are the actual value and the derivative of the same
physical scalar at the inverse chart point. -/
theorem materialScoreJets_value_first (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (c : M) (t : Fin p → ℝ) (y : E) (i : N) :
    materialScoreJets A coords f₀ c (t,y) i =
      (affineGlobalField A f₀ (coords t) i ((extChartAt I c).symm y),
       fderiv ℝ (affineGlobalField A f₀ (coords t) i ∘ (extChartAt I c).symm) y) := rfl

/-- Inputs to both score recipes. Ordinary inputs occur solely through
their actual firsts in the held score. -/
def materialScoreInput {q : ℕ} (protectedNames : Finset (Fin q))
    (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (jets : E → N → ℝ × (E →L[ℝ] ℝ)) (y : E) : E × (K → ℝ × (E →L[ℝ] ℝ)) :=
  (y, specialJetReadout names (jets y))

/-- The fixed-plane condition on the measured matrix for this chart and
this parameter, with admissibility tested on the same special jets. -/
def MaterialScoreChart.sparse (S : MaterialScoreChart n E K L)
    (protectedNames : Finset (Fin (verticalSlotCount n))) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (host : Set E) (jets : E → N → ℝ × (E →L[ℝ] ℝ)) (v : ℕ) : Prop :=
  ∀ y ∈ host, let u := materialScoreInput protectedNames names jets y
    u ∈ S.domain → ∀ e : Finset (Fin (verticalSlotCount n)), e.card ≤ 35 * ceilSqrt n →
      ∀ s : Finset L, s.card = (123*n+39)/40 →
      SparseSpecialSynthesis (Matrix.of (retainedSpecialScoreTable protectedNames e s
        (S.old u) (S.optional u))) v (846*ceilSqrt n-1)

/-- The conclusion holds at each chart point where the actual special
values meet the recipe's open domain. The domain may depend on the
perturbed jets as well as on the material point. -/
def MaterialScoreChart.excludes (S : MaterialScoreChart n E K L)
    (protectedNames : Finset (Fin (verticalSlotCount n))) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (host : Set E) (jets : E → N → ℝ × (E →L[ℝ] ℝ)) : Prop :=
  ∀ y ∈ host, let u := materialScoreInput protectedNames names jets y
    u ∈ S.domain → ∀ e : Finset (Fin (verticalSlotCount n)), e.card ≤ 35 * ceilSqrt n →
    ∀ s : Finset L, s.card = (123*n+39)/40 → ∀ w : Fin (criticalDim n) → ℝ,
      (∀ i ∉ e, actualRawHeldScore protectedNames names S.pack (jets y) (S.old u) i w = 0) →
      (∀ i ∈ s, dotProduct (S.optional u i) w = 0) → w = 0

/-- Pay the entire codimension bill directly on the finite matrix being
tested. Both the star size and the deletion fee are already numerical. -/
theorem materialRawScore_rank_bill {n v : ℕ} {J : Type*} (hn : fixedDimensionThreshold ≤ n)
    (protectedNames erased : Finset (Fin (verticalSlotCount n))) (s : Finset J)
    (R : Matrix (Fin (Fintype.card (RetainedSpecialName protectedNames erased s))) (Fin (criticalDim n)) ℝ)
    (he : erased.card ≤ 35 * ceilSqrt n) (hs : s.card = (123*n+39)/40)
    (hR : SparseSpecialSynthesis R v (846*ceilSqrt n-1)) :
    n + (criticalDim n - R.rank) ≤ Fintype.card (RetainedOrdinaryName protectedNames erased) := by
  obtain ⟨F, star, hF, hdegree, hrel⟩ := hR
  apply rawScoreDimension_of_sparse_relations protectedNames erased s R F hF star hdegree hrel
  have hcost := (fixed_scoreListMargins hn).baseline
  omega

/-- One physical chart, allowing moving domains of the retained special
firsts. The rank bill is discharged at the actual parameter, so the sparse
implication can be combined with another conull election independently. -/
theorem ae_affineMaterialRawScores (hn : fixedDimensionThreshold ≤ n)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (hdim : Module.finrank ℝ E = n) (c : M) (S : MaterialScoreChart n E K L)
    (protectedNames : Finset (Fin (verticalSlotCount n))) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (v : ℕ) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
      let jets := fun y => materialScoreJets A coords f₀ c (t,y)
      S.sparse protectedNames names (extChartAt I c).target jets v →
      S.excludes protectedNames names (extChartAt I c).target jets := by
  let e := extChartAt I c
  let raw := materialScoreJets A coords f₀ c
  let input := fun z : (Fin p → ℝ) × E => (z.2, specialJetReadout names (raw z))
  let base : Set ((Fin p → ℝ) × E) := univ ×ˢ e.target
  let U := base ∩ input ⁻¹' S.domain
  have hopen : IsOpen base := isOpen_univ.prod (isOpen_extChartAt_target (I := I) c)
  have hsraw : ContDiffOn ℝ ∞ raw base := materialScoreJets_smooth A coords f₀ hf c
  have hinput : ContinuousOn input base :=
    continuous_snd.continuousOn.prodMk ((specialJetReadout names).continuous.comp_continuousOn hsraw.continuousOn)
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hbase := hopen.mem_nhds hz.1
    have hcont := hinput.continuousAt hbase
    exact Filter.inter_mem hbase (hcont (S.open_domain.mem_nhds hz.2))
  have hsub (z) (hz : z ∈ U) : Function.Surjective (fderiv ℝ (fun t => raw (t,z.2)) z.1) :=
    materialScoreJets_submersive A coords f₀ hf c z.1 z.2 hz.1.2
  have hall := ae_rawDeletionExclusion_of_score_ranks (Module.finBasis ℝ (E →L[ℝ] ℝ))
    protectedNames names S.pack S.injective S.symmetric raw S.old S.optional U hU
    (hsraw.mono Set.inter_subset_left) S.domain S.open_domain S.old_smooth S.optional_smooth
    (fun _ hz => hz.2) hsub (35*ceilSqrt n) ((123*n+39)/40)
  filter_upwards [hall] with t ht
  dsimp only [MaterialScoreChart.excludes]
  intro hsparse y hy hallowed erased he s hs w hold hopt
  have hdimScores (x : {x : E // (t,x) ∈ U}) (e' : Finset (Fin (verticalSlotCount n)))
      (he' : e'.card ≤ 35*ceilSqrt n) (s' : Finset L) (hs' : s'.card = (123*n+39)/40) :
      Module.finrank ℝ E + (criticalDim n - (Matrix.of (retainedSpecialScoreTable protectedNames e' s'
        (S.old (input (t,x.val))) (S.optional (input (t,x.val))))).rank) ≤
        Fintype.card (RetainedOrdinaryName protectedNames e') := by
    rw [hdim]
    apply materialRawScore_rank_bill hn protectedNames e' s' _ he' hs'
    exact hsparse x.val x.property.1.2 x.property.2 e' he' s' hs'
  let x : {x : E // (t,x) ∈ U} := ⟨y, ⟨⟨mem_univ _, hy⟩, hallowed⟩⟩
  exact ht hdimScores x erased he s hs w hold hopt

/-- Score implications in all centers are statements about jets of one
global tuple. Local recipes and their admissible domains can differ
between charts. -/
def AllMaterialScoreCharts (A : FiniteJetAtlas I M) (g : N → M → ℝ)
    (score : A.centers → MaterialScoreChart n E K L)
    (protectedNames : Finset (Fin (verticalSlotCount n))) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (v : ℕ) : Prop :=
  ∀ c : A.centers, let e := extChartAt I (c : M)
    let jets := fun (y : E) (i : N) =>
      (g i (e.symm y), fderiv ℝ (g i ∘ e.symm) y)
    (score c).sparse protectedNames names e.target jets v →
    (score c).excludes protectedNames names e.target jets

theorem ae_allMaterialScoreCharts (hn : fixedDimensionThreshold ≤ n)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (hdim : Module.finrank ℝ E = n) (score : A.centers → MaterialScoreChart n E K L)
    (protectedNames : Finset (Fin (verticalSlotCount n))) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (v : ℕ) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
      AllMaterialScoreCharts A (affineGlobalField A f₀ (coords t)) score protectedNames names v := by
  exact ae_all_iff.mpr (fun c : A.centers =>
    ae_affineMaterialRawScores hn A coords f₀ hf hdim c (score c) protectedNames names v)

/-- Interpret chart scores as global material scores. On any admissible
chart it suffices to transport a stress into its coordinate vector,
respecting vanishing of the same old and optional rows. Domains may be
selected separately at each point. -/
theorem AllMaterialScoreCharts.deletion {V : Type*} [Zero V]
    {A : FiniteJetAtlas I M} {g : N → M → ℝ} {score : A.centers → MaterialScoreChart n E K L}
    {protectedNames : Finset (Fin (verticalSlotCount n))} {names : K ⊕ OrdinaryScoreName protectedNames ↪ N}
    {v : ℕ} (hscore : AllMaterialScoreCharts A g score protectedNames names v)
    (held : M → Fin (verticalSlotCount n) → V → ℝ) (optional : M → L → V → ℝ)
    (hsparse : ∀ c : A.centers, let e := extChartAt I (c : M)
      let jets := fun (y : E) (i : N) => (g i (e.symm y), fderiv ℝ (g i ∘ e.symm) y)
      (score c).sparse protectedNames names e.target jets v)
    (hread : ∀ (x : M) (w : V), ∃ c : A.centers, let e := extChartAt I (c : M)
      let jets := fun (y : E) (i : N) => (g i (e.symm y), fderiv ℝ (g i ∘ e.symm) y)
      let u := materialScoreInput protectedNames names jets (e x)
      x ∈ e.source ∧ u ∈ (score c).domain ∧ ∃ z : Fin (criticalDim n) → ℝ,
        (z = 0 → w = 0) ∧
        (∀ i, held x i w = 0 → actualRawHeldScore protectedNames names (score c).pack (jets (e x)) ((score c).old u) i z = 0) ∧
        (∀ i, optional x i w = 0 → dotProduct ((score c).optional u i) z = 0)) :
    RawDeletionExclusion held optional (35*ceilSqrt n) ((123*n+39)/40) := by
  intro x erased he s hs w hold hopt
  obtain ⟨c, hx, hO, z, hz, ha, hb⟩ := hread x w
  exact hz (hscore c (hsparse c) _ ((extChartAt I (c : M)).map_source hx) hO erased he s hs z
    (fun i hi => ha i (hold i hi)) (fun i hi => hb i (hopt i hi)))

end RawCharts

section CommonElection

variable {n p : ℕ} {E H M N D Site K L : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [Fintype N] [Countable D] [Fintype K] [Fintype L]

/-- Elect on the original parameter space, for any continuous linear
coordinate identification. An additional conull geometric condition can
be imposed at the same step. The open set is in the actual atlas family,
and every chart rank, ordinary inertia score and raw chart score reads
the tuple of functions returned at this single parameter. -/
theorem electJointMaterialScalar (hn : fixedDimensionThreshold ≤ n)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (hdim : Module.finrank ℝ E = n)
    (joint : Fin (2*(n/2)) ↪ N) (basic : Fin (n/20) ↪ N) (color : Fin (2*(n/2)) → Bool)
    (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (active : D → Finset Site) (name : Site → Finset (Fin (2*(n/2))))
    (siteColor : Site → Fin (fundedColors n)) (hcolor : ∀ d, Set.InjOn siteColor (↑(active d) : Set Site))
    (hinv : ∀ d, verticalSlotCount n ≤ count d + inertiaBatchSlots n + 13579*(n*ceilSqrt n))
    (hsize : ∀ d a, a ∈ (active d).image name → a.card ≤ 2)
    (score : A.centers → MaterialScoreChart n E K L)
    (protectedNames : Finset (Fin (verticalSlotCount n))) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (v : ℕ) (P : FiniteJetParameters A N → Prop)
    (hP : ∀ᵐ a ∂(volume : Measure (Fin p → ℝ)), P (coords a))
    (U : Set (FiniteJetParameters A N)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ t ∈ U, let g := affineGlobalField A f₀ t
      P t ∧ (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (g i)) ∧
      MaterialRankInertia I g joint basic color count live active name ∧
      AllMaterialScoreCharts A g score protectedNames names v := by
  have hreal := ae_materialRankInertia hn A coords f₀ hf b hdim joint basic color count live
    active name siteColor hcolor hinv hsize
  have hraw := ae_allMaterialScoreCharts hn A coords f₀ hf hdim score protectedNames names v
  have hopen : IsOpen (coords ⁻¹' U) := hU.preimage coords.continuous
  obtain ⟨u, hu⟩ := hne
  have hmem : (coords ⁻¹' U).Nonempty := ⟨coords.symm u, by simpa using hu⟩
  obtain ⟨a, ha, haP, har, has⟩ :=
    ((frequently_ae_mem_iff.mpr (hopen.measure_pos volume hmem).ne').and_eventually
      (hP.and (hreal.and hraw))).exists
  exact ⟨coords a, ha, haP, fun i => (hf i).add (finiteJetField_contMDiff A _ i), har, has⟩

end CommonElection

/-- The threshold is the same closed number as in the arithmetic theorem.
The manifold, chart count, scalar labels, score recipes, original maps and
parameter neighborhoods are quantified only after the dimension is fixed.
The conclusion includes the original affine scalar parameter as a witness. -/
theorem fixed_jointMaterialElection :
    ∀ n ≥ fixedDimensionThreshold, FixedDimensionNumerics n ∧
    ∀ {E H M N D Site K L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
      [Fintype N] [Countable D] [Fintype K] [Fintype L],
    ∀ (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ) (_ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
      (b : Module.Basis (Fin n) ℝ E) (_ : Module.finrank ℝ E = n)
      (joint : Fin (2*(n/2)) ↪ N) (basic : Fin (n/20) ↪ N) (color : Fin (2*(n/2)) → Bool)
      (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N)
      (active : D → Finset Site) (name : Site → Finset (Fin (2*(n/2))))
      (siteColor : Site → Fin (fundedColors n)),
    (∀ d, Set.InjOn siteColor (↑(active d) : Set Site)) →
    (∀ d, verticalSlotCount n ≤ count d + inertiaBatchSlots n + 13579*(n*ceilSqrt n)) →
    (∀ d a, a ∈ (active d).image name → a.card ≤ 2) →
    ∀ (score : A.centers → MaterialScoreChart n E K L)
      (protectedNames : Finset (Fin (verticalSlotCount n))) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
      (v : ℕ) (U : Set (FiniteJetParameters A N)), IsOpen U → U.Nonempty →
      ∃ t ∈ U, let g := affineGlobalField A f₀ t
        (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (g i)) ∧
        MaterialRankInertia I g joint basic color count live active name ∧
        AllMaterialScoreCharts A g score protectedNames names v := by
  intro n hn
  refine ⟨fixedDimensionNumerics hn, ?_⟩
  intro E H M N D Site K L e₁ e₂ e₃ htop I bnd mtop chart haus man fN cD fK fL
    A f₀ hf b hdim joint basic color count live active name siteColor hcolor hinv hsize
    score protectedNames names v U hU hne
  let coords := globalAtlasCoordinates (N := N) A
  obtain ⟨t, ht, _, hs, hr, hraw⟩ := electJointMaterialScalar hn A coords f₀ hf b hdim
    joint basic color count live active name siteColor hcolor hinv hsize score protectedNames names v
    (fun _ => True) (Filter.Eventually.of_forall (fun _ => trivial)) U hU hne
  exact ⟨t, ht, hs, hr, hraw⟩

end CriticalEmbedding.Endpoint
