import CriticalEmbedding.Coefficients.RealInertiaElection
import CriticalEmbedding.Coefficients.MaterialRawScores
import CriticalEmbedding.Coefficients.RetainedMaskElection
import CriticalEmbedding.Coefficients.BundleMaskedSpan
import CriticalEmbedding.Incidence.MeasuringCoupling

/-! A common C05 coupling window on the elected material scalar tuple.
The measuring inverse, the material score margin, and the finite-order
installation estimates all use the same coupling. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Bundle Manifold Filter MeasureTheory Continuation Incidence Function
open scoped Classical Topology ContDiff BigOperators AtlasParameterInstances

section Measuring

variable {Site Color N E H M : Type*} [Fintype Site] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

def solvedScalarFamily (layout : MeasuringLayout Site Color N) (selector : Site → M → ℝ)
    (base : M → N → ℝ) (ε : ℝ) (x : M) : N → ℝ :=
  couplingInverse (layout.operator selector) (ε,x) (base x)

@[simp] theorem solvedScalarFamily_zero (layout : MeasuringLayout Site Color N)
    (selector : Site → M → ℝ) (base : M → N → ℝ) : solvedScalarFamily layout selector base 0 = base := by
  funext x
  simp [solvedScalarFamily, couplingInverse, couplingOperator]

/-- Finite-order constants can grow with the derivative order. The chart
buffers and the positive coupling radius are fixed before the order. -/
theorem solvedScalarFamily_all_orders (layout : MeasuringLayout Site Color N)
    (selector : Site → M → ℝ) (base : M → N → ℝ)
    (hs : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (selector i)) (hb : ContMDiff I 𝓘(ℝ,N → ℝ) ∞ base)
    (a : ℝ) (ha : 0 < a) :
    ∃ (t : Finset M) (K : t → Set M) (δ : ℝ), 0 < δ ∧ δ ≤ a ∧
      (∀ c, IsCompact (K c)) ∧ (∀ c, K c ⊆ (extChartAt I (c : M)).source) ∧
      (∀ x : M, ∃ c : t, x ∈ interior (K c)) ∧
      (∀ ε : ℝ, |ε| ≤ δ → ContMDiff I 𝓘(ℝ,N → ℝ) ∞ (solvedScalarFamily layout selector base ε) ∧
        ∀ x, couplingOperator (layout.operator selector) (ε,x) (solvedScalarFamily layout selector base ε x) = base x) ∧
      ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, |ε| ≤ δ → ∀ c : t, ∀ s : {u : ℝ // 0 < u},
        (s : ℝ) ≤ 1 → let e := extChartAt I (c : M)
        Installation.WeightedJetBound r s (e '' K c) (solvedScalarFamily layout selector base ε ∘ e.symm) C := by
  let L := layout.operator selector
  have hL : ContMDiff I 𝓘(ℝ,(N → ℝ) →L[ℝ] (N → ℝ)) ∞ L :=
    contMDiff_finsetSum fun s _ => (hs s).smul contMDiff_const
  obtain ⟨b, hbpos, Ω, hΩ, hsl, _, _, hΦ, hunit⟩ :=
    manifoldSmallCouplingOn L base univ univ isOpen_univ isCompact_univ (subset_refl _) hL.contMDiffOn hb.contMDiffOn
  obtain ⟨b', hb'pos, hsm⟩ := layout.exists_solved_material selector base hs hb
  obtain ⟨t, K, hK, hchart, hcov⟩ := existsCoveringCompactChartBuffers (M := M) I
  let δ := min a (min b b')
  have hd : 0 < δ := lt_min ha (lt_min hbpos hb'pos)
  have hdb : δ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hdb' : δ ≤ b' := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t, K, δ, hd, min_le_left _ _, hK, hchart, hcov, ?_, ?_⟩
  · intro ε hε
    exact hsm ε (by have h := abs_le.mp (hε.trans hdb'); exact h)
  · intro r
    obtain ⟨C, hC, hbound⟩ := compactManifoldParameterFiniteOrders (I := I)
      (D := t) (V := fun _ => N → ℝ) r (fun _ z => couplingInverse L z (base z.2))
      (fun c => (c : M)) (Icc (-δ) δ) K isCompact_Icc hK hchart (fun _ => Ω) (fun _ => hΩ)
      (fun _ z hz => hsl ⟨⟨(neg_le_neg hdb).trans hz.1.1, hz.1.2.trans hdb⟩, mem_univ _⟩)
      (fun _ => hΦ.of_le (by simp))
    refine ⟨C, hC, ?_⟩
    intro ε hε c s hs'
    refine ⟨hC.le, ?_⟩
    intro j hj y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ s.property.le hs')).trans (hbound c j hj ε (abs_le.mp hε) x hx)

end Measuring

section MarkedScores

variable {n q : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- All first-mark spanning and second-mark dimension estimates obtained
from the same fixed-list Gram bound. The lower bound on the held kernel is
rank-nullity and accounts for every held row. -/
theorem physical_marked_score_consequences (hn : 100 ≤ n) (hq : q = (n-1).choose 2)
    (hV : Module.finrank ℝ V = (n+1).choose 2)
    (B : V →L[ℝ] (Fin q → ℝ)) (row : RetainedOldLineName n → V →L[ℝ] ℝ)
    (mask : RetainedOldLineName n → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hfixed : ∀ s : Finset (RetainedOldLineName n), s.card = (31*n+9)/10 →
      ∀ v : V, B v = 0 → κ*‖v‖^2 ≤ ∑ i ∈ s, (mask i * row i v)^2) :
    let T := maskedRestriction B row mask
    (∀ s : Finset (RetainedOldLineName n), 4*n - n/20 + 1 ≤ s.card →
      Submodule.span ℝ (range fun i : s => T i.val) = ⊤) ∧
    ∀ s : Finset (RetainedOldLineName n), s.card = 7*n/5 →
      CompletedListFloor T s ((31*n+9)/10) κ ∧
      2*(n/20)+8 < Module.finrank ℝ (Stress.markedRowSpan T s) := by
  let m := (31*n+9)/10
  have hcard : Fintype.card (RetainedOldLineName n) = 4*n := by simp [RetainedOldLineName, Fintype.card_sum]; omega
  have hm : m ≤ Fintype.card (RetainedOldLineName n) := by rw [hcard]; dsimp [m]; omega
  obtain ⟨h1,h2⟩ := masked_activation_and_completion B row mask m hm κ hκ hfixed
  refine ⟨fun s hs => h1 s ((varyingScoreListBudget (by omega : 0<n)).le.trans hs), ?_⟩
  intro s hs
  obtain ⟨hfloor, hdim⟩ := h2 s (by dsimp [m]; omega)
  have hr := B.toLinearMap.finrank_range_add_finrank_ker
  have hrr : Module.finrank ℝ B.toLinearMap.range ≤ q := by
    simpa only [Module.finrank_fin_fun] using (Submodule.finrank_le B.toLinearMap.range)
  have htotal := stressHeldCount (by omega : 0<n)
  have hd := distinguishingScoreDimension hn
  dsimp [m] at hdim
  exact ⟨hfloor, by omega⟩

end MarkedScores

section ProtectedPotentials

variable {E H M N K R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [Fintype K] [Fintype N] [Fintype R] {n p q : ℕ}

/-- The protected scalar recipe can use frozen material cutoffs, all shared
registers, their fixed integer combinations and the supplementary scalar
slots. The ordinary slots are literal independent names of the same tuple. -/
def namedPotential (protectedNames : Finset (Fin q)) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (recipe : Fin q → M × (K → ℝ) → ℝ) (g : N → M → ℝ) (i : Fin q) (x : M) : ℝ :=
  if hi : i ∈ protectedNames then recipe i (x, fun k => g (names (.inl k)) x)
  else g (names (.inr ⟨i,hi⟩)) x

def namedCharacter {J : Type*} {protectedNames : Finset (Fin q)} (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (chars : Matrix J R ℤ) (reg : R → K) (g : N → M → ℝ) (j : J) (x : M) : ℝ :=
  dotProduct (fun a => (chars j a : ℝ)) (fun a => g (names (.inl (reg a))) x)

theorem namedPotential_smooth (protectedNames : Finset (Fin q)) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (recipe : Fin q → M × (K → ℝ) → ℝ)
    (hr : ∀ i, ContMDiff (I.prod 𝓘(ℝ,K → ℝ)) 𝓘(ℝ,ℝ) ∞ (recipe i))
    (g : N → M → ℝ) (hg : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (g j)) :
    ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (namedPotential protectedNames names recipe g i) := by
  intro i
  by_cases hi : i ∈ protectedNames
  · have he : namedPotential protectedNames names recipe g i =
        fun x => recipe i (x, fun k => g (names (.inl k)) x) := funext fun _ => dif_pos hi
    rw [he]
    exact (hr i).comp (contMDiff_id.prodMk (contMDiff_pi_module_iff.mpr fun k => hg _))
  · have he : namedPotential protectedNames names recipe g i =
        g (names (.inr ⟨i,hi⟩)) := funext fun _ => dif_neg hi
    rw [he]
    exact hg _

theorem namedCharacter_smooth {J : Type*} {protectedNames : Finset (Fin q)}
    (names : K ⊕ OrdinaryScoreName protectedNames ↪ N) (chars : Matrix J R ℤ) (reg : R → K)
    (g : N → M → ℝ) (hg : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (g i)) (j : J) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (namedCharacter names chars reg g j) := by
  unfold namedCharacter dotProduct
  exact contMDiff_finsetSum fun a _ => contMDiff_const.mul (hg _)

private def recipeChart (c : M) (f : M × (K → ℝ) → ℝ) (z : E × (K → ℝ)) : ℝ :=
  f ((extChartAt I c).symm z.1,z.2)

private theorem smooth_recipeChart (c : M) (f : M × (K → ℝ) → ℝ)
    (hf : ContMDiff (I.prod 𝓘(ℝ,K → ℝ)) 𝓘(ℝ,ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (recipeChart (I := I) c f) ((extChartAt I c).target ×ˢ univ) := by
  have hfst : ContMDiff 𝓘(ℝ,E × (K → ℝ)) 𝓘(ℝ,E) ∞ Prod.fst := contDiff_fst.contMDiff
  have hsnd : ContMDiff 𝓘(ℝ,E × (K → ℝ)) 𝓘(ℝ,K → ℝ) ∞ Prod.snd := contDiff_snd.contMDiff
  exact (hf.comp_contMDiffOn (((contMDiffOn_extChartAt_symm c).comp hfst.contMDiffOn
    (fun _ hz => hz.1)).prodMk hsnd.contMDiffOn)).contDiffOn

def protectedChartFirst (b : Module.Basis (Fin n) ℝ E) (c : M) (f : M × (K → ℝ) → ℝ)
    (z : E × (K → ℝ × (Fin n → ℝ))) (j : Fin n) : ℝ :=
  fderiv ℝ (recipeChart (I := I) c f) (z.1,fun k => (z.2 k).1) (b j, fun k => (z.2 k).2 j)

def protectedChartRows (b : Module.Basis (Fin n) ℝ E) (c : M)
    (recipe : Fin q → M × (K → ℝ) → ℝ) (z : E × (K → ℝ × (Fin n → ℝ))) (i : Fin q) :
    Fin ((n+1).choose 2) → ℝ :=
  materialSquareRow (protectedChartFirst (I := I) b c (recipe i) z)

/-- Smoothness of the actual protected first as a function of chart point,
all retained scalar values, and their chart firsts. -/
theorem protectedChartFirst_smooth (b : Module.Basis (Fin n) ℝ E) (c : M)
    (f : M × (K → ℝ) → ℝ) (hf : ContMDiff (I.prod 𝓘(ℝ,K → ℝ)) 𝓘(ℝ,ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (protectedChartFirst (I := I) b c f) ((extChartAt I c).target ×ˢ univ) := by
  let T := (extChartAt I c).target
  let base (z : E × (K → ℝ × (Fin n → ℝ))) := (z.1, fun k => (z.2 k).1)
  have hbase : ContDiff ℝ ∞ base := by dsimp [base]; fun_prop
  apply contDiffOn_pi.mpr
  intro j
  have hD : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (recipeChart (I := I) c f) z) (T ×ˢ univ) :=
    (smooth_recipeChart c f hf).fderiv_of_isOpen
      ((isOpen_extChartAt_target (I := I) c).prod isOpen_univ) (by simp)
  apply (hD.comp hbase.contDiffOn (fun _ hz => ⟨hz.1, mem_univ _⟩)).clm_apply
  exact (show ContDiff ℝ ∞ (fun z : E × (K → ℝ × (Fin n → ℝ)) => (b j, fun k => (z.2 k).2 j)) by fun_prop).contDiffOn

theorem protectedChartRows_smooth (b : Module.Basis (Fin n) ℝ E) (c : M)
    (recipe : Fin q → M × (K → ℝ) → ℝ)
    (hr : ∀ i, ContMDiff (I.prod 𝓘(ℝ,K → ℝ)) 𝓘(ℝ,ℝ) ∞ (recipe i)) :
    ContDiffOn ℝ ∞ (protectedChartRows (I := I) b c recipe) ((extChartAt I c).target ×ˢ univ) := by
  have hα (i : Fin q) := protectedChartFirst_smooth b c (recipe i) (hr i)
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  exact (contDiffOn_const.clm_apply (hα i)).clm_apply (hα i)

private theorem smoothScalar_in_chart (c : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
    {x : E} (hx : x ∈ (extChartAt I c).target) :
    DifferentiableAt ℝ (f ∘ (extChartAt I c).symm) x :=
  (((hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn).contDiffAt
    ((isOpen_extChartAt_target (I := I) c).mem_nhds hx)).differentiableAt (by simp)

/-- The special score uses the derivative of the named scalar itself,
including all material derivatives of the frozen cutoff and template. -/
theorem protectedChartFirst_affine (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (c : M) (protectedNames : Finset (Fin q)) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (recipe : Fin q → M × (K → ℝ) → ℝ) (hr : ∀ i, ContMDiff (I.prod 𝓘(ℝ,K → ℝ)) 𝓘(ℝ,ℝ) ∞ (recipe i))
    (t : Fin p → ℝ) (x : E) (hx : x ∈ (extChartAt I c).target) (i : Fin q) (hi : i ∈ protectedNames) :
    let jets := specialJetReadout names (affineMaterialReadings A coords f₀ b c (t,x))
    let g := affineGlobalField A f₀ (coords t)
    protectedChartFirst (I := I) b c (recipe i) (x,jets) =
      fun j => fderiv ℝ (namedPotential protectedNames names recipe g i ∘ (extChartAt I c).symm) x (b j) := by
  let e := extChartAt I c
  let g := affineGlobalField A f₀ (coords t)
  let ψ (y : E) (k : K) := g (names (.inl k)) (e.symm y)
  let D : E →L[ℝ] (K → ℝ) := ContinuousLinearMap.pi (fun k => fderiv ℝ (fun y => ψ y k) x)
  have hψ : HasFDerivAt ψ D x := hasFDerivAt_pi.mpr fun k =>
    (smoothScalar_in_chart c ((hf _).add (finiteJetField_contMDiff A (coords t) _)) hx).hasFDerivAt
  have hR := ((smooth_recipeChart c _ (hr i)).contDiffAt
    (((isOpen_extChartAt_target (I := I) c).prod isOpen_univ).mem_nhds
      (show (x,ψ x) ∈ e.target ×ˢ univ from ⟨hx,mem_univ _⟩))).differentiableAt (by simp)
  have hgraph := (hasFDerivAt_id x).prodMk hψ
  have hchain := (hR.hasFDerivAt.comp x hgraph).fderiv
  funext j
  change fderiv ℝ (recipeChart (I := I) c (recipe i)) (x,ψ x) (b j, D (b j)) = _
  simp only [namedPotential, dif_pos hi, Function.comp_def]
  exact (DFunLike.congr_fun hchain (b j)).symm

end ProtectedPotentials

section IntrinsicElection

variable {E H M N K R J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [Fintype K] [Fintype N] [Fintype R] [Fintype J] {n p q : ℕ}

/-- The zero-coupling election expressed solely in terms of genuine
material scalar differentials and intrinsic quadratic forms. -/
def MaterialDeletedSquares (base : M → Fin q → ℝ) (optional : J → M → ℝ) (erased count : ℕ) : Prop :=
  ∀ x (e : Finset (Fin q)), e.card ≤ erased → ∀ s : Finset J, s.card = count →
    ∀ Q : QuadraticForm ℝ (TangentSpace I x →L[ℝ] ℝ),
    (∀ j ∉ e, Q (mvfderiv I (fun y => base y j) x) = 0) →
    (∀ j ∈ s, Q (mvfderiv I (optional j) x) = 0) → Q = 0

theorem affineRawDeletion_intrinsic (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (protectedNames : Finset (Fin q)) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (recipe : Fin q → M × (K → ℝ) → ℝ) (hr : ∀ i, ContMDiff (I.prod 𝓘(ℝ,K → ℝ)) 𝓘(ℝ,ℝ) ∞ (recipe i))
    (chars : Matrix J R ℤ) (reg : R → K) (t : Fin p → ℝ) (maxErased : ℕ)
    (hraw : ∀ c : A.centers, AffineChartRawDeletion A coords f₀ b c.val protectedNames names chars reg
      (protectedChartRows (I := I) b c.val recipe) maxErased t) :
    let g := affineGlobalField A f₀ (coords t)
    MaterialDeletedSquares (I := I) (fun x i => namedPotential protectedNames names recipe g i x)
      (namedCharacter names chars reg g) maxErased ((123*n+39)/40) := by
  intro g
  have hg (j : N) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (g j) := (hf j).add (finiteJetField_contMDiff A (coords t) j)
  intro x erased he s hs Q hheld hopt
  by_contra hne
  obtain ⟨c, hx, _⟩ := A.covers x
  let e := extChartAt I c.val
  let raw := affineMaterialReadings A coords f₀ b c.val (t,e x)
  let spec := specialJetReadout names raw
  obtain ⟨P, hP, hsym, _, hpolar⟩ := materialPolarWitness b c.val x hx Q hne
  obtain ⟨w, hw⟩ := materialStress_represents P hsym
  have hrw (f : M → ℝ) (h : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) :
      let α := fun i => fderiv ℝ (f ∘ e.symm) (e x) (b i)
      materialStress n w α α = 2 * Q (mvfderiv I f x) := by
    rw [hw]
    exact hpolar f (h.mdifferentiableAt (by simp))
  have ho (j : Fin q) (hj : j ∉ erased) : actualRawHeldScore protectedNames names (materialStress n)
      raw (protectedChartRows (I := I) b c.val recipe (e x,spec)) j w = 0 := by
    let f := namedPotential protectedNames names recipe g j
    have hscore := hrw f (namedPotential_smooth protectedNames names recipe hr g hg j)
    have hz : Q (mvfderiv I f x) = 0 := hheld j hj
    rw [hz,mul_zero] at hscore
    by_cases hmem : j ∈ protectedNames
    · simp only [actualRawHeldScore,dif_pos hmem,protectedChartRows,materialSquareRow_apply]
      rw [protectedChartFirst_affine A coords f₀ hf b c.val protectedNames names recipe hr t (e x)
        (e.map_source hx) j hmem]
      exact hscore
    · simp only [actualRawHeldScore,dif_neg hmem]
      have heq : f = g (names (.inr ⟨j,hmem⟩)) := funext fun _ => dif_neg hmem
      rw [heq] at hscore
      exact hscore
  have hop (j : J) (hj : j ∈ s) : dotProduct (optionalCharacterRows chars reg spec j) w = 0 := by
    have h := affine_optionalCharacterRows_eq_square A coords f₀ hf b c.val protectedNames names chars reg t
      (e x) (e.map_source hx) j w
    have hscore := hrw (namedCharacter names chars reg g j) (namedCharacter_smooth names chars reg g hg j)
    exact h.trans (hscore.trans (by rw [hopt j hj, mul_zero]))
  have hz := hraw c ⟨e x,e.map_source hx⟩ erased he s hs w ho hop
  apply hP
  have hentry : materialStressEntries n w = P := coordinateStress_injective n hw
  rw [hz] at hentry
  exact hentry.symm.trans (show materialStressEntries n 0 = 0 from rfl)

/-- One physical tuple from the genuine affine atlas. The only generic
hypothesis is the sparse formal test on this same old table and these same
character rows. The intrinsic material relation test is a conclusion. -/
theorem elect_material_deleted_squares (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (protectedNames : Finset (Fin q)) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (recipe : Fin q → M × (K → ℝ) → ℝ) (hr : ∀ i, ContMDiff (I.prod 𝓘(ℝ,K → ℝ)) 𝓘(ℝ,ℝ) ∞ (recipe i))
    (chars : Matrix J R ℤ) (reg : R → K) {v Δ maxErased C : ℕ}
    (hq : q = (n-1).choose 2) (htail : 6400*(C+1) ≤ n) (hcost : (maxErased+2*(Δ+1))^2 ≤ C*n)
    (U : Set (Fin p → ℝ)) (hU : 0 < volume U)
    (hprior : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), t ∈ U → ∀ c : A.centers,
      AffineChartSparseTest A coords f₀ b c.val protectedNames names chars reg
        (protectedChartRows (I := I) b c.val recipe) v Δ maxErased t) :
    ∃ t ∈ U, let g := affineGlobalField A f₀ (coords t)
      let base := fun x i => namedPotential protectedNames names recipe g i x
      let optional := namedCharacter names chars reg g
      ContMDiff I 𝓘(ℝ,Fin q → ℝ) ∞ base ∧ (∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (optional j)) ∧
      MaterialDeletedSquares (I := I) base optional maxErased ((123*n+39)/40) := by
  let old := fun c : A.centers => protectedChartRows (I := I) b c.val recipe
  obtain ⟨t, ht, hg, hraw, _⟩ := exists_material_raw_election A coords f₀ hf b protectedNames names chars reg
    old (fun c => (extChartAt I c.val).target ×ˢ univ)
    (fun c => (isOpen_extChartAt_target (I := I) c.val).prod isOpen_univ)
    (fun c => protectedChartRows_smooth b c.val recipe hr) (fun _ _ _ hx => ⟨hx,mem_univ _⟩)
    hq htail hcost U hU hprior
  exact ⟨t, ht, contMDiff_pi_module_iff.mpr (namedPotential_smooth protectedNames names recipe hr _ hg),
    namedCharacter_smooth names chars reg _ hg,
    affineRawDeletion_intrinsic A coords f₀ hf b protectedNames names recipe hr chars reg t maxErased hraw⟩

end IntrinsicElection

section CoupledRows

variable {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup D] [Module ℝ D]

/-- A stress acts on the square of the actual material covector. -/
def intrinsicSquareReading (σ : V →ₗ[ℝ] QuadraticForm ℝ D) (a : D) : V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => σ v a
      map_add' := fun u v => by simp
      map_smul' := fun c v => by simp }

end CoupledRows

section Window

variable {Site Color Mark E H M : Type*} [Fintype Site]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [TopologicalSpace Mark] [CompactSpace Mark] {n q k m : ℕ}

abbrev StressCoordinateModel (n : ℕ) := EuclideanSpace ℝ (Fin ((n+1).choose 2))

variable {V : ℝ × Mark → Type*} [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace (StressCoordinateModel n) V)] [FiberBundle (StressCoordinateModel n) V]
  [VectorBundle ℝ (StressCoordinateModel n) V] [IsContinuousRiemannianBundle (StressCoordinateModel n) V]

/-- The actual pulse-scaled squares and the two coded harmonic sums on the
coupled stress fiber. Every held square uses the corresponding measuring
potential from the *same* solved array. -/
def coupledPhysicalHeld (foot : Mark → M)
    (σ : ∀ z : ℝ × Mark, V z →ₗ[ℝ] QuadraticForm ℝ (TangentSpace I (foot z.2) →L[ℝ] ℝ))
    (layout : MeasuringLayout Site Color (Fin q)) (sw donor : Site → M → ℝ)
    (base : M → Fin q → ℝ) (receiver : Fin q → Fin 2) (diag : ℝ × Mark → Fin q → ℝ)
    (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
    (harm : (z : ℝ × Mark) → Fin 2 → Fin k → V z →L[ℝ] ℝ)
    (z : ℝ × Mark) : V z →L[ℝ] (Fin q → ℝ) := by
  letI := VectorBundle.finiteDimensional ℝ (StressCoordinateModel n) V z
  exact ContinuousLinearMap.pi fun j =>
    diag z j • intrinsicSquareReading (σ z)
      (mvfderiv I (fun y => solvedScalarFamily layout sw base z.1 y j) (foot z.2)) +
    (δ * siteAmplitude layout.target donor j (foot z.2)) •
      ∑ l, (code.mulVec (detector j) l) • harm z (receiver j) l

def physicalOptionalReading (foot : Mark → M)
    (σ : ∀ z : ℝ × Mark, V z →ₗ[ℝ] QuadraticForm ℝ (TangentSpace I (foot z.2) →L[ℝ] ℝ))
    (opt : RetainedOldLineName n → M → ℝ) (z : ℝ × Mark) (i : RetainedOldLineName n) : V z →L[ℝ] ℝ := by
  letI := VectorBundle.finiteDimensional ℝ (StressCoordinateModel n) V z
  exact intrinsicSquareReading (σ z) (mvfderiv I (opt i) (foot z.2))

/-- The value of the actual C05 conclusion for a particular measuring
system, installed cutoffs and physical bundle maps. -/
def PhysicalWindow (layout : MeasuringLayout Site Color (Fin q)) (sw : Site → M → ℝ)
    (base : M → Fin q → ℝ) (B : (z : ℝ × Mark) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : ℝ × Mark) → RetainedOldLineName n → V z →L[ℝ] ℝ)
    (mask : ℝ × Mark → RetainedOldLineName n → ℝ) : Prop :=
  ∃ (t : Finset M) (K : t → Set M) (a κ : ℝ), 0 < a ∧ 0 < κ ∧
    (∀ c, IsCompact (K c)) ∧ (∀ c, K c ⊆ (extChartAt I (c : M)).source) ∧
    (∀ x : M, ∃ c : t, x ∈ interior (K c)) ∧
    (∀ r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, |ε| ≤ a → ∀ c : t, ∀ s : {u : ℝ // 0 < u}, (s : ℝ) ≤ 1 →
      let e := extChartAt I (c : M)
      Installation.WeightedJetBound r s (e '' K c) (solvedScalarFamily layout sw base ε ∘ e.symm) C) ∧
    ∀ ε : ℝ, |ε| ≤ a →
      ContMDiff I 𝓘(ℝ,Fin q → ℝ) ∞ (solvedScalarFamily layout sw base ε) ∧
      (∀ x, couplingOperator (layout.operator sw) (ε,x) (solvedScalarFamily layout sw base ε x) = base x) ∧
      ∀ mark : Mark, let z := (ε,mark)
        let T := maskedRestriction (B z) (row z) (mask z)
        (∀ s : Finset (RetainedOldLineName n), s.card = (31*n+9)/10 → ∀ v : V z, B z v = 0 →
          κ*‖v‖^2 ≤ ∑ i ∈ s, (mask z i * row z i v)^2) ∧
        (∀ s : Finset (RetainedOldLineName n), (31*n+9)/10 ≤ s.card →
          Submodule.span ℝ (range fun i : s => T i.val) = ⊤) ∧
        (∀ s : Finset (RetainedOldLineName n), s.card ≤ (31*n+9)/10 →
          CompletedListFloor T s ((31*n+9)/10) κ ∧
          Module.finrank ℝ (B z).toLinearMap.ker + s.card - (31*n+9)/10 ≤
            Module.finrank ℝ (Stress.markedRowSpan T s)) ∧
        (∀ s : Finset (RetainedOldLineName n), s.card = 7*n/5 →
          2*(n/20)+8 < Module.finrank ℝ (Stress.markedRowSpan T s))

/-- The same elected mask program supplies its outer measuring selectors,
its inner donor amplitudes and all mask losses. The physical section
regularity is used only at the zero-coupling slice. -/
theorem physicalWindow_of_active_site_bound
    (htail : 6400*(2048+1) ≤ n) (hq : q = (n-1).choose 2)
    (layout : MeasuringLayout Site Color (Fin q))
    (tag : Site → RetainedPlanePoint n ⊕ RetainedOldLineName n)
    (K U : Site → Set M) (F Vf : RetainedOldLineName n → Set M)
    (f sf : RetainedOldLineName n → M → ℝ) (donor sw : Site → M → ℝ)
    (hmasks : OldMaskLayout I (retainedPointStar (n := n) (by omega)) tag K U F Vf (retainedOldMaskLoss n)
      f sf donor sw)
    (hsite : ∀ x : M, (activeSiteNames donor x).card ≤ siteColorBound (2^retainedPlaneExponent n+1))
    (base : M → Fin q → ℝ) (hb : ContMDiff I 𝓘(ℝ,Fin q → ℝ) ∞ base)
    (opt : RetainedOldLineName n → M → ℝ)
    (hraw : MaterialDeletedSquares (I := I) base opt (siteColorBound (2^retainedPlaneExponent n+1))
      ((123*n+39)/40))
    (foot : Mark → M)
    (σ : ∀ z : ℝ × Mark, V z →ₗ[ℝ] QuadraticForm ℝ (TangentSpace I (foot z.2) →L[ℝ] ℝ))
    (hσ : ∀ z, Injective (σ z))
    (receiver : Fin q → Fin 2) (diag : ℝ × Mark → Fin q → ℝ) (hdiag : ∀ mark j, diag (0,mark) j ≠ 0)
    (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
    (harm : (z : ℝ × Mark) → Fin 2 → Fin k → V z →L[ℝ] ℝ) :
    let B := coupledPhysicalHeld (n := n) foot σ layout sw donor base receiver diag δ code detector harm
    let row := physicalOptionalReading (n := n) foot σ opt
    let mask := fun (z : ℝ × Mark) i => oldOptionalMask (retainedPointStar (n := n) (by omega)) tag sf sw i (foot z.2)
    (∀ s : Finset (RetainedOldLineName n), s.card = (31*n+9)/10 → ∀ mark : Mark,
      ContinuousAt (fun z : ℝ × Mark =>
        (TotalSpace.mk' (StressCoordinateModel n →L[ℝ] EuclideanSpace ℝ (Fin q ⊕ RetainedOldLineName n)) z
          (heldMaskedReadout (B z) (row z) (mask z) s) :
          TotalSpace (StressCoordinateModel n →L[ℝ] EuclideanSpace ℝ (Fin q ⊕ RetainedOldLineName n))
            (fun z => V z →L[ℝ] Bundle.Trivial (ℝ × Mark) (EuclideanSpace ℝ (Fin q ⊕ RetainedOldLineName n)) z))) (0,mark)) →
    PhysicalWindow (I := I) layout sw base B row mask := by
  letI : ∀ z, FiniteDimensional ℝ (V z) := fun z => VectorBundle.finiteDimensional ℝ (StressCoordinateModel n) V z
  intro B row mask hcont
  have hn : 0 < n := by omega
  obtain ⟨hcost, hloss⟩ := oldMaskLayout_score_budget I htail tag K U F Vf f sf donor sw hmasks foot
  obtain ⟨κ, hκ, hnear⟩ := compact_bundle_masked_scores (S := StressCoordinateModel n)
    B row mask (0 : ℝ) ((123*n+39)/40) (retainedOldMaskLoss n) ((31*n+9)/10)
    hcost hcont hloss (by
      intro mark w hw hne s hs
      let x := foot mark
      let erased := (activeSiteNames donor x).image layout.target
      by_contra hall
      apply hne
      apply (hσ (0,mark))
      rw [map_zero]
      apply hraw x erased (Finset.card_image_le.trans (hsite x)) s hs
      · intro i hi
        have hz := siteAmplitude_eq_zero_off_targets layout.target donor x i hi
        have heq := congrFun hw i
        change diag (0,mark) i * σ (0,mark) w
          (mvfderiv I (fun y => solvedScalarFamily layout sw base 0 y i) x) +
          (δ * siteAmplitude layout.target donor i x) * _ = 0 at heq
        simp only [solvedScalarFamily_zero, hz, mul_zero, zero_mul, add_zero] at heq
        exact (mul_eq_zero.mp heq).resolve_left (hdiag mark i)
      · intro i hi
        by_contra h
        exact hall ⟨i,hi,h⟩)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨t, K', a, ha, hsmall, hK, hchart, hcov, hsolve, hjets⟩ :=
    solvedScalarFamily_all_orders layout sw base hmasks.selector_smooth hb (r/2) (half_pos hr)
  refine ⟨t,K',a,κ,ha,hκ,hK,hchart,hcov,hjets,?_⟩
  intro ε hε
  refine ⟨(hsolve ε hε).1,(hsolve ε hε).2,?_⟩
  intro mark
  have hd : dist ε 0 < r := by
    simpa only [Real.dist_eq,sub_zero] using (hε.trans hsmall).trans_lt (half_lt_self hr)
  have hfixed (s : Finset (RetainedOldLineName n)) (hs : s.card = (31*n+9)/10) := hball hd s hs mark
  have hsize : (31*n+9)/10 ≤ Fintype.card (RetainedOldLineName n) := by
    simp only [RetainedOldLineName, Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨hspan,hsecond⟩ := masked_activation_and_completion (B (ε,mark)) (row (ε,mark)) (mask (ε,mark))
    _ hsize κ hκ hfixed
  have hdV : Module.finrank ℝ (V (ε,mark)) = (n+1).choose 2 := by
    let z := (ε,mark)
    let e := (trivializationAt (StressCoordinateModel n) V z).continuousLinearEquivAt ℝ z
      (mem_baseSet_trivializationAt (StressCoordinateModel n) V z)
    simpa [StressCoordinateModel] using e.toLinearEquiv.finrank_eq
  have hm := physical_marked_score_consequences (by omega : 100 ≤ n) hq hdV (B (ε,mark))
    (row (ε,mark)) (mask (ε,mark)) κ hκ hfixed
  exact ⟨hfixed,hspan,hsecond,fun s hs => (hm.2 s hs).2⟩

/-- The same elected mask program supplies its outer measuring selectors,
its inner donor amplitudes and all mask losses. The physical section
regularity is used only at the zero-coupling slice. -/
theorem physicalWindow_of_material_election
    (htail : 6400*(2048+1) ≤ n) (hq : q = (n-1).choose 2)
    (layout : MeasuringLayout Site (Fin (siteColorBound (2^retainedPlaneExponent n+1))) (Fin q))
    (tag : Site → RetainedPlanePoint n ⊕ RetainedOldLineName n)
    (K U : Site → Set M) (F Vf : RetainedOldLineName n → Set M)
    (f sf : RetainedOldLineName n → M → ℝ) (donor sw : Site → M → ℝ)
    (hmasks : OldMaskLayout I (retainedPointStar (n := n) (by omega)) tag K U F Vf (retainedOldMaskLoss n)
      f sf donor sw)
    (hcolor : ∀ i j, i ≠ j → layout.color i = layout.color j → Disjoint (K i) (K j))
    (base : M → Fin q → ℝ) (hb : ContMDiff I 𝓘(ℝ,Fin q → ℝ) ∞ base)
    (opt : RetainedOldLineName n → M → ℝ)
    (hraw : MaterialDeletedSquares (I := I) base opt (siteColorBound (2^retainedPlaneExponent n+1))
      ((123*n+39)/40))
    (foot : Mark → M)
    (σ : ∀ z : ℝ × Mark, V z →ₗ[ℝ] QuadraticForm ℝ (TangentSpace I (foot z.2) →L[ℝ] ℝ))
    (hσ : ∀ z, Injective (σ z))
    (receiver : Fin q → Fin 2) (diag : ℝ × Mark → Fin q → ℝ) (hdiag : ∀ mark j, diag (0,mark) j ≠ 0)
    (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
    (harm : (z : ℝ × Mark) → Fin 2 → Fin k → V z →L[ℝ] ℝ) :
    let B := coupledPhysicalHeld (n := n) foot σ layout sw donor base receiver diag δ code detector harm
    let row := physicalOptionalReading (n := n) foot σ opt
    let mask := fun (z : ℝ × Mark) i => oldOptionalMask (retainedPointStar (n := n) (by omega)) tag sf sw i (foot z.2)
    (∀ s : Finset (RetainedOldLineName n), s.card = (31*n+9)/10 → ∀ mark : Mark,
      ContinuousAt (fun z : ℝ × Mark =>
        (TotalSpace.mk' (StressCoordinateModel n →L[ℝ] EuclideanSpace ℝ (Fin q ⊕ RetainedOldLineName n)) z
          (heldMaskedReadout (B z) (row z) (mask z) s) :
          TotalSpace (StressCoordinateModel n →L[ℝ] EuclideanSpace ℝ (Fin q ⊕ RetainedOldLineName n))
            (fun z => V z →L[ℝ] Bundle.Trivial (ℝ × Mark) (EuclideanSpace ℝ (Fin q ⊕ RetainedOldLineName n)) z))) (0,mark)) →
    PhysicalWindow (I := I) layout sw base B row mask := by
  have hsite (x : M) : (activeSiteNames donor x).card ≤ siteColorBound (2^retainedPlaneExponent n+1) := by
    simpa only [Fintype.card_fin] using colored_site_tsupport_card_le K donor layout.color hcolor
      (fun t => (hmasks.donor_incidence t).mpr) x
  exact physicalWindow_of_active_site_bound htail hq layout tag K U F Vf f sf donor sw hmasks hsite
    base hb opt hraw foot σ hσ receiver diag hdiag δ code detector harm

end Window

section MaterialContinuity

variable {E H M Mark : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [TopologicalSpace Mark]
  {n : ℕ}

/-- The native chart coframe, defined on the actual tangent fibers. -/
def chartCotangent (b : Module.Basis (Fin n) ℝ E) (c x : M) (i : Fin n) :
    TangentSpace I x →L[ℝ] ℝ :=
  (b.coord i).toContinuousLinearMap.comp (mvfderiv I (extChartAt I c) x)

private theorem chartCotangent_expansion (b : Module.Basis (Fin n) ℝ E) (c x : M)
    (hx : x ∈ (extChartAt I c).source) (f : M → ℝ) (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f x) :
    mvfderiv I f x = ∑ i, fderiv ℝ (f ∘ (extChartAt I c).symm) (extChartAt I c x) (b i) •
      chartCotangent (I := I) b c x i := by
  rw [mvfderiv_eq_chart_first hx hf]
  let d := fderiv ℝ (f ∘ (extChartAt I c).symm) (extChartAt I c x)
  ext v
  let u := mvfderiv I (extChartAt I c) x v
  change d u = _
  rw [← b.sum_repr u, map_sum]
  simp only [map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem chart_quadratic_square (b : Module.Basis (Fin n) ℝ E) (c x : M)
    (hx : x ∈ (extChartAt I c).source) (Q : QuadraticForm ℝ (TangentSpace I x →L[ℝ] ℝ))
    (f : M → ℝ) (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f x) :
    let a := fun i => fderiv ℝ (f ∘ (extChartAt I c).symm) (extChartAt I c x) (b i)
    2 * Q (mvfderiv I f x) = ∑ i, ∑ j, (a i * a j) *
      Q.polarBilin (chartCotangent (I := I) b c x i) (chartCotangent (I := I) b c x j) := by
  intro a
  have he : 2 * Q (mvfderiv I f x) = Q.polarBilin (mvfderiv I f x) (mvfderiv I f x) := by
    rw [QuadraticMap.polarBilin_apply_apply,Q.polar_self,two_smul,two_mul]
  rw [he, chartCotangent_expansion b c x hx f hf]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [a]
  simp only [QuadraticMap.polarBilin_apply_apply]
  rw [QuadraticMap.polar_comm Q (chartCotangent (I := I) b c x j) (chartCotangent (I := I) b c x i)]
  <;> ring

theorem continuous_chart_partial (b : Module.Basis (Fin n) ℝ E) (c : M)
    (foot : Mark → M) (hfoot : Continuous foot) (mark : Mark) (hx : foot mark ∈ (extChartAt I c).source)
    (φ : ℝ × M → ℝ) (Ω : Set (ℝ × M)) (hΩ : IsOpen Ω) (hbase : (0,foot mark) ∈ Ω)
    (hφ : ContMDiffOn ((𝓘(ℝ,ℝ)).prod I) 𝓘(ℝ,ℝ) ∞ φ Ω) (i : Fin n) :
    ContinuousAt (fun z : ℝ × Mark => fderiv ℝ (fun y => φ (z.1,(extChartAt I c).symm y))
        ((extChartAt I c) (foot z.2)) (b i)) (0,mark) := by
  let e := extChartAt I c
  let g (w : ℝ × E) := φ (w.1,e.symm w.2)
  let h (z : ℝ × Mark) := (z.1,e (foot z.2))
  obtain ⟨U,hU,hg,hmem⟩ := existsOpenJointChartDomain (I := I) 2 φ c Ω hΩ (hφ.of_le (by simp))
  have hzero : h (0,mark) ∈ U := hmem 0 (foot mark) hx hbase
  have hfoot' : ContinuousAt (fun z : ℝ × Mark => foot z.2) (0,mark) :=
    (hfoot.comp continuous_snd).continuousAt
  have hchart : ContinuousAt e (foot mark) :=
    (continuousOn_extChartAt c).continuousAt ((isOpen_extChartAt_source c).mem_nhds hx)
  have hsecond : ContinuousAt (fun z : ℝ × Mark => e (foot z.2)) (0,mark) := by
    change Tendsto (e ∘ fun z : ℝ × Mark => foot z.2) (𝓝 (0,mark)) (𝓝 (e (foot mark)))
    exact (show Tendsto e (𝓝 (foot mark)) (𝓝 (e (foot mark))) from hchart).comp hfoot'
  have hh : ContinuousAt h (0,mark) := continuous_fst.continuousAt.prodMk hsecond
  have hd : ContDiffOn ℝ 1 (fun w => fderiv ℝ g w) U := hg.fderiv_of_isOpen hU (by norm_num)
  have he : ∀ᶠ z : ℝ × Mark in 𝓝 (0,mark), h z ∈ U :=
    hh.preimage_mem_nhds (hU.mem_nhds hzero)
  have agree : (fun z : ℝ × Mark => fderiv ℝ (fun y => φ (z.1,e.symm y)) (e (foot z.2)) (b i)) =ᶠ[𝓝 (0,mark)]
      (fun z => fderiv ℝ g (h z) (0,b i)) := by
    filter_upwards [he] with z hz
    have hgz := ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
    exact DFunLike.congr_fun ((hgz.comp (h z).2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 (h z).2)).fderiv) (b i)
  exact (((hd.continuousOn.continuousAt (hU.mem_nhds hzero)).comp hh).clm_apply
    continuousAt_const).congr_of_eventuallyEq agree

private theorem continuousAt_sum_real {X J : Type*} [TopologicalSpace X]
    (t : Finset J) (f : J → X → ℝ) (x : X) (hf : ∀ j ∈ t, ContinuousAt (f j) x) :
    ContinuousAt (fun y => ∑ j ∈ t, f j y) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : X => (0:ℝ)) x)
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Continuity of evaluation follows from continuity of the coefficients
of the *given stress* on its actual chart coframe and joint smoothness of
the scalar. This applies to positive coupling as the marks and tangent
fibers move. -/
theorem continuousAt_material_square_of_chart (b : Module.Basis (Fin n) ℝ E) (c : M)
    (foot : Mark → M) (hfoot : Continuous foot) (mark : Mark) (hx : foot mark ∈ (extChartAt I c).source)
    (Q : (z : ℝ × Mark) → QuadraticForm ℝ (TangentSpace I (foot z.2) →L[ℝ] ℝ))
    (hQ : ∀ i j, ContinuousAt (fun z : ℝ × Mark => (Q z).polarBilin
      (chartCotangent (I := I) b c (foot z.2) i) (chartCotangent (I := I) b c (foot z.2) j)) (0,mark))
    (φ : ℝ × M → ℝ) (Ω : Set (ℝ × M)) (hΩ : IsOpen Ω) (hbase : (0,foot mark) ∈ Ω)
    (hφ : ContMDiffOn ((𝓘(ℝ,ℝ)).prod I) 𝓘(ℝ,ℝ) ∞ φ Ω) :
    ContinuousAt (fun z : ℝ × Mark => Q z (mvfderiv I (fun y => φ (z.1,y)) (foot z.2))) (0,mark) := by
  let e := extChartAt I c
  let coeff (z : ℝ × Mark) (i : Fin n) := fderiv ℝ (fun y => φ (z.1,e.symm y)) (e (foot z.2)) (b i)
  have hcoeff := continuous_chart_partial b c foot hfoot mark hx φ Ω hΩ hbase hφ
  have hmodel : ContinuousAt (fun z : ℝ × Mark => (1/2 : ℝ) * ∑ i, ∑ j,
      (coeff z i * coeff z j) * (Q z).polarBilin (chartCotangent (I := I) b c (foot z.2) i)
        (chartCotangent (I := I) b c (foot z.2) j)) (0,mark) :=
    continuousAt_const.mul (continuousAt_sum_real _ _ _ (fun i _ => continuousAt_sum_real _ _ _ (fun j _ =>
      ((hcoeff i).mul (hcoeff j)).mul (hQ i j))))
  apply hmodel.congr_of_eventuallyEq
  have hfoot' : Continuous (fun z : ℝ × Mark => foot z.2) := hfoot.comp continuous_snd
  have hpair : Continuous (fun z : ℝ × Mark => (z.1,foot z.2)) := continuous_fst.prodMk hfoot'
  filter_upwards [hfoot'.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source c).mem_nhds hx),
    hpair.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hbase)] with z hz hΩz
  have hfixed : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun y => φ (z.1,y)) (foot z.2) :=
    (hφ.contMDiffAt (hΩ.mem_nhds hΩz)).comp _ (contMDiffAt_const.prodMk contMDiffAt_id)
  have he := chart_quadratic_square b c (foot z.2) hz (Q z) _ (hfixed.mdifferentiableAt (by simp))
  change 2 * Q z (mvfderiv I (fun y => φ (z.1,y)) (foot z.2)) =
    ∑ i, ∑ j, (coeff z i * coeff z j) * (Q z).polarBilin
      (chartCotangent (I := I) b c (foot z.2) i) (chartCotangent (I := I) b c (foot z.2) j) at he
  change _ = (1/2:ℝ) * _
  rw [← he]
  ring

end MaterialContinuity

section NativeReadouts

variable {Site Color Mark E H M : Type*} [Fintype Site]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [TopologicalSpace Mark] [CompactSpace Mark] {n q k m : ℕ}

variable {V : ℝ × Mark → Type*} [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace (StressCoordinateModel n) V)] [FiberBundle (StressCoordinateModel n) V]
  [VectorBundle ℝ (StressCoordinateModel n) V] [IsContinuousRiemannianBundle (StressCoordinateModel n) V]

def localStressVector (mark : Mark) (u : StressCoordinateModel n) (z : ℝ × Mark) : V z :=
  (trivializationAt (StressCoordinateModel n) V (0,mark)).symmL ℝ z u

/-- Continuity of the original stress tensor components in the material
coframe. It is independent of every mask, measuring array and tested list. -/
def NativeStressContinuous (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M)
    (σ : ∀ z : ℝ × Mark, V z →ₗ[ℝ] QuadraticForm ℝ (TangentSpace I (foot z.2) →L[ℝ] ℝ)) : Prop :=
  ∀ (mark : Mark) (u : StressCoordinateModel n) (i j : Fin n),
    ContinuousAt (fun z : ℝ × Mark => (σ z (localStressVector (V := V) mark u z)).polarBilin
      (chartCotangent (I := I) b (foot mark) (foot z.2) i)
      (chartCotangent (I := I) b (foot mark) (foot z.2) j)) (0,mark)

/-- The assembled Hom-section continuity required by compactness follows
from the native tensor entries, the individual harmonic sections and the
physical smooth scalar fields. -/
theorem coupled_named_readout_continuousAt
    (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot)
    (σ : ∀ z : ℝ × Mark, V z →ₗ[ℝ] QuadraticForm ℝ (TangentSpace I (foot z.2) →L[ℝ] ℝ))
    (hσ : NativeStressContinuous (V := V) b foot σ)
    (layout : MeasuringLayout Site Color (Fin q)) (sw donor : Site → M → ℝ)
    (hsw : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (sw j)) (hdonor : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (donor j))
    (base : M → Fin q → ℝ) (hb : ContMDiff I 𝓘(ℝ,Fin q → ℝ) ∞ base)
    (opt : RetainedOldLineName n → M → ℝ) (ho : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (opt i))
    (maskBase : RetainedOldLineName n → M → ℝ) (hm : ∀ j, Continuous (maskBase j))
    (receiver : Fin q → Fin 2) (diag : ℝ × Mark → Fin q → ℝ) (hdiag : ∀ i, Continuous (fun z => diag z i))
    (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
    (harm : (z : ℝ × Mark) → Fin 2 → Fin k → V z →L[ℝ] ℝ)
    (hh : ∀ (mark : Mark) (u : StressCoordinateModel n) i j,
      ContinuousAt (fun z => harm z i j (localStressVector (V := V) mark u z)) (0,mark))
    (s : Finset (RetainedOldLineName n)) (mark : Mark) :
    let B := coupledPhysicalHeld (n := n) foot σ layout sw donor base receiver diag δ code detector harm
    let row := physicalOptionalReading (n := n) foot σ opt
    let mask := fun (z : ℝ × Mark) i => maskBase i (foot z.2)
    ContinuousAt (fun z : ℝ × Mark =>
      (TotalSpace.mk' (StressCoordinateModel n →L[ℝ] EuclideanSpace ℝ (Fin q ⊕ RetainedOldLineName n)) z
        (heldMaskedReadout (B z) (row z) (mask z) s) :
        TotalSpace (StressCoordinateModel n →L[ℝ] EuclideanSpace ℝ (Fin q ⊕ RetainedOldLineName n))
          (fun z => V z →L[ℝ] Bundle.Trivial (ℝ × Mark) (EuclideanSpace ℝ (Fin q ⊕ RetainedOldLineName n)) z))) (0,mark) := by
  intro B row mask
  let L := layout.operator sw
  have hL : ContMDiff I 𝓘(ℝ,(Fin q → ℝ) →L[ℝ] (Fin q → ℝ)) ∞ L :=
    contMDiff_finsetSum fun s _ => (hsw s).smul contMDiff_const
  obtain ⟨a,ha,Ω,hΩ,hsl,_,_,hΦ,_⟩ := manifoldSmallCouplingOn L base univ univ isOpen_univ isCompact_univ
    (subset_refl _) hL.contMDiffOn hb.contMDiffOn
  have hzero : (0,foot mark) ∈ Ω := hsl ⟨⟨neg_nonpos.mpr ha.le,ha.le⟩,mem_univ _⟩
  let Y := EuclideanSpace ℝ (Fin q ⊕ RetainedOldLineName n)
  let Z := ℝ × Mark
  let eqY := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q ⊕ RetainedOldLineName n => ℝ)).symm
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  apply continuousAt_clm_apply.mpr
  intro u
  let v := localStressVector (V := V) mark u
  let Q (z : Z) := σ z (v z)
  have hcs := continuousAt_material_square_of_chart b (foot mark) foot hfoot mark
    (mem_extChartAt_source (I := I) (foot mark)) Q (hσ mark u)
  have hbase (i : Fin q) : ContinuousAt (fun z : Z =>
      Q z (mvfderiv I (fun y => solvedScalarFamily layout sw base z.1 y i) (foot z.2))) (0,mark) := by
    apply hcs (fun z => solvedScalarFamily layout sw base z.1 z.2 i) Ω hΩ hzero
    exact (ContinuousLinearMap.proj i : (Fin q → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn hΦ
  have hopt (i : RetainedOldLineName n) : ContinuousAt (fun z : Z => Q z (mvfderiv I (opt i) (foot z.2))) (0,mark) :=
    hcs (fun z => opt i z.2) univ isOpen_univ (mem_univ _) ((ho i).comp contMDiff_snd).contMDiffOn
  have hfoot' := hfoot.comp (continuous_snd : Continuous (@Prod.snd ℝ Mark))
  have hheld (i : Fin q) : ContinuousAt (fun z : Z => B z (v z) i) (0,mark) := by
    have hsite : ContinuousAt (fun z : Z => siteAmplitude layout.target donor i (foot z.2)) (0,mark) :=
      ((siteAmplitude_contMDiff layout.target donor hdonor i).continuous.comp hfoot').continuousAt
    have hsum := continuousAt_sum_real Finset.univ
      (fun l (z : Z) => code.mulVec (detector i) l * harm z (receiver i) l (v z)) (0,mark)
      (fun l _ => continuousAt_const.mul (hh mark u _ l))
    have hδ : ContinuousAt (fun z : Z => δ * siteAmplitude layout.target donor i (foot z.2)) (0,mark) :=
      continuousAt_const.mul hsite
    have h := ((hdiag i).continuousAt.mul (hbase i)).add (hδ.mul hsum)
    have eq : (fun z : Z => B z (v z) i) =
        ((fun z : Z => diag z i) * (fun z : Z => Q z (mvfderiv I
          (fun y => solvedScalarFamily layout sw base z.1 y i) (foot z.2))) +
        (fun z : Z => δ * siteAmplitude layout.target donor i (foot z.2)) *
          (fun z : Z => ∑ j, code.mulVec (detector i) j * harm z (receiver i) j (v z))) := by
      funext z
      simp [B,coupledPhysicalHeld,ContinuousLinearMap.sum_apply,intrinsicSquareReading,smul_eq_mul,Q]
    rw [eq]
    exact h
  have hrow (j : RetainedOldLineName n) : ContinuousAt (fun z : Z => row z j (v z)) (0,mark) := hopt j
  have harray : ContinuousAt (fun z : Z => (heldMaskedReadout (B z) (row z) (mask z) s (v z) :
      Fin q ⊕ RetainedOldLineName n → ℝ)) (0,mark) := by
    apply continuousAt_pi.mpr
    rintro (i | j)
    · exact hheld i
    · by_cases hj : j ∈ s
      · have hm' : ContinuousAt (fun z : Z => mask z j) (0,mark) := ((hm j).comp hfoot').continuousAt
        simp only [heldMaskedReadout_optional,if_pos hj]
        exact hm'.mul (hrow j)
      · simp only [heldMaskedReadout_optional,if_neg hj]
        exact continuousAt_const
  have hvec := eqY.continuous.continuousAt.comp harray
  change ContinuousAt (fun z : Z => ((Bundle.Trivial.trivialization Z Y).continuousLinearMapAt ℝ z)
    (heldMaskedReadout (B z) (row z) (mask z) s (v z))) (0,mark)
  simp only [Bundle.Trivial.continuousLinearMapAt_trivialization,ContinuousLinearMap.id_apply]
  let sampled (z : Z) := heldMaskedReadout (B z) (row z) (mask z) s (v z)
  have eq : sampled = eqY ∘ (fun z : Z => (sampled z).ofLp) := by
    funext z
    exact (eqY.apply_symm_apply (sampled z)).symm
  change ContinuousAt sampled (0,mark)
  rw [eq]
  exact hvec

end NativeReadouts

section Main

variable {Site Mark E H M N K R : Type*} [Fintype Site] [Fintype K] [Fintype R] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [TopologicalSpace Mark] [CompactSpace Mark] {n q p k m : ℕ}
  {V : ℝ × Mark → Type*} [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace (StressCoordinateModel n) V)] [FiberBundle (StressCoordinateModel n) V]
  [VectorBundle ℝ (StressCoordinateModel n) V] [IsContinuousRiemannianBundle (StressCoordinateModel n) V]

/-- C05 on the one affine tuple from the raw election. Layouts can be
selected afterward. In particular the inner donor and its actual outer
selector may depend on this tuple. The physical square, cutoff and kernel
tests are all conclusions. The material inputs are the native continuous
stress tensor and the original marked harmonic coefficient sections. -/
theorem exists_physical_coefficient_window
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (protectedNames : Finset (Fin q)) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (recipe : Fin q → M × (K → ℝ) → ℝ) (hr : ∀ i, ContMDiff (I.prod 𝓘(ℝ,K → ℝ)) 𝓘(ℝ,ℝ) ∞ (recipe i))
    (chars : Matrix (RetainedOldLineName n) R ℤ) (reg : R → K) {v Δ C : ℕ}
    (hq : q = (n-1).choose 2) (hsparseTail : 6400*(C+1) ≤ n) (hmaskTail : 6400*(2048+1) ≤ n)
    (hcost : (siteColorBound (2^retainedPlaneExponent n+1) + 2*(Δ+1))^2 ≤ C*n)
    (region : Set (Fin p → ℝ)) (hregion : 0 < volume region)
    (hprior : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), t ∈ region → ∀ c : A.centers,
      AffineChartSparseTest A coords f₀ b c.val protectedNames names chars reg
        (protectedChartRows (I := I) b c.val recipe) v Δ (siteColorBound (2^retainedPlaneExponent n+1)) t) :
    ∃ t ∈ region, let g := affineGlobalField A f₀ (coords t)
      let base := fun x i => namedPotential protectedNames names recipe g i x
      let opt := namedCharacter names chars reg g
      ContMDiff I 𝓘(ℝ,Fin q → ℝ) ∞ base ∧ (∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (opt j)) ∧
      ∀ (layout : MeasuringLayout Site (Fin (siteColorBound (2^retainedPlaneExponent n+1))) (Fin q))
        (tag : Site → RetainedPlanePoint n ⊕ RetainedOldLineName n) (core allowed : Site → Set M)
        (flags flagBuffer : RetainedOldLineName n → Set M)
        (f sf : RetainedOldLineName n → M → ℝ) (donor sw : Site → M → ℝ),
      OldMaskLayout I (retainedPointStar (n := n) (by omega)) tag core allowed flags flagBuffer
        (retainedOldMaskLoss n) f sf donor sw →
      (∀ i j, i ≠ j → layout.color i = layout.color j → Disjoint (core i) (core j)) →
      ∀ (foot : Mark → M), Continuous foot →
      ∀ (σ : ∀ z : ℝ × Mark, V z →ₗ[ℝ] QuadraticForm ℝ (TangentSpace I (foot z.2) →L[ℝ] ℝ)),
      (∀ z, Injective (σ z)) → NativeStressContinuous (V := V) b foot σ →
      ∀ (receiver : Fin q → Fin 2) (diag : ℝ × Mark → Fin q → ℝ),
      (∀ i, Continuous (fun z => diag z i)) → (∀ mark j, diag (0,mark) j ≠ 0) →
      ∀ (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
        (harm : (z : ℝ × Mark) → Fin 2 → Fin k → V z →L[ℝ] ℝ),
      (∀ (mark : Mark) (u : StressCoordinateModel n) i j,
        ContinuousAt (fun z => harm z i j (localStressVector (V := V) mark u z)) (0,mark)) →
      PhysicalWindow (I := I) layout sw base
        (coupledPhysicalHeld (n := n) foot σ layout sw donor base receiver diag δ code detector harm)
        (physicalOptionalReading (n := n) foot σ opt)
        (fun z i => oldOptionalMask (retainedPointStar (n := n) (by omega)) tag sf sw i (foot z.2)) := by
  obtain ⟨t,ht,hb,ho,hraw⟩ := elect_material_deleted_squares A coords f₀ hf b protectedNames names recipe hr
    chars reg hq hsparseTail hcost region hregion hprior
  refine ⟨t,ht,hb,ho,?_⟩
  intro layout tag core allowed flags flagBuffer f sf donor sw hmasks hcolor foot hfoot σ hσ hσc
    receiver diag hD hdiag δ code detector harm hh
  apply physicalWindow_of_material_election hmaskTail hq layout tag core allowed flags flagBuffer f sf donor sw hmasks hcolor
    _ hb _ hraw foot σ hσ receiver diag hdiag δ code detector harm
  exact fun s _ mark => coupled_named_readout_continuousAt b foot hfoot σ hσc layout sw donor
    hmasks.selector_smooth hmasks.donor_smooth _ hb _ ho _ (fun i => (hmasks.mask_smooth i).continuous)
    receiver diag hD δ code detector harm hh s mark

end Main

#print axioms affineRawDeletion_intrinsic
#print axioms exists_physical_coefficient_window

end CriticalEmbedding.Coefficients
