import CriticalEmbedding.Coefficients.IntegralSparseWindow
import CriticalEmbedding.Coefficients.MaterialFlagStarRows

/-!
# Compact stability of the actual rewritten rows

The smooth supplementary scalar fields and the actual buffered cutoffs
are fixed throughout the numerical election. The relation matrix below
reads squares of the original global differentials. A positive-rank
chart and a zero-cutoff boundary are both covered by the same smooth
global scalar formula, so the resulting open set needs no stratification
of the zero sets of the cutoffs.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Function Set Manifold MeasureTheory CriticalEmbedding.Incidence Continuation
  Incidence.MasterGroup Incidence.FundedBaseline Incidence.FundedInventory Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister
open scoped Classical ContDiff Topology BigOperators AtlasParameterInstances

section ScalarFamilies

variable {W M E H S J : Type*} [TopologicalSpace W] [Fintype S] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n : ℕ}

/-- A continuous family of coefficients against fixed smooth scalar
potentials gives jointly continuous true firsts in the finite atlas. -/
theorem continuous_atlasFirst_from_fixed_fields (atlas : FiniteJetAtlas I M)
    (b : Module.Basis (Fin n) ℝ E) (atoms : S → M → ℝ) (ha : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (atoms j))
    (coef : W → S → ℝ) (hc : ∀ j, Continuous (fun w => coef w j)) (j : AtlasDirection atlas n) :
    Continuous (fun z : W × M => atlasScalarFirst atlas b (linearMaterialPotential (coef z.1) atoms) z.2 j) := by
  have eq (w : W) (x : M) :
      atlasScalarFirst atlas b (linearMaterialPotential (coef w) atoms) x j =
      ∑ i : S, coef w i * atlasScalarFirst atlas b (atoms i) x j := by
    have h := congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L (atlasDirectionVector atlas b x j))
      (linearMaterialPotential_first (I := I) (coef w) atoms ha x)
    rw [atlasScalarFirst_intrinsic atlas b _ (linearMaterialPotential_smooth _ atoms ha)] 
    simp only [atlasScalarFirst_intrinsic atlas b _ (ha _),intrinsicScalarFirst,linearMaterialFirst,
      LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.coe_coe] at h ⊢
    exact h
  simp_rw [eq]
  exact continuous_finsetSum _ fun i _ => ((hc i).comp continuous_fst).mul
    ((atlasScalarFirst_contMDiff atlas b (atoms i) (ha i) j).continuous.comp continuous_snd)

/-- A rectangular real matrix for the whole material square map. -/
def scalarAtlasTable (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : J → M → ℝ) (x : M) : Matrix (AtlasDirection atlas n × AtlasDirection atlas n) J ℝ :=
  fun ij k => atlasScalarFirst atlas b (F k) x ij.1 * atlasScalarFirst atlas b (F k) x ij.2

theorem scalarAtlasTable_kernel (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : J → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i)) (x : M) :
    (scalarAtlasTable atlas b F x).mulVecLin.ker =
      (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x)).ker := by
  ext u
  have atlasIff := atlasSquareSection_relation atlas b F hf x u
  change (scalarAtlasTable atlas b F x).mulVec u = 0 ↔
    Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x) u=0
  rw [Fintype.linearCombination_apply,← atlasIff]
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : AtlasDirection atlas n × AtlasDirection atlas n => ℝ)
  have cols : e (∑ j : J, u j • atlasSquareSection atlas b (F j) x) = (scalarAtlasTable atlas b F x).mulVec u := by
    funext ij
    simp [atlasSquareSection,e,scalarAtlasTable,Matrix.mulVec,dotProduct,mul_comm]
  constructor
  · intro h
    apply e.injective
    rw [map_zero,cols]
    exact h
  · intro h
    change (scalarAtlasTable atlas b F x).mulVec u = 0
    rw [← cols,h,map_zero]

variable {P : Type*} [PseudoMetricSpace P]

/-- Strict lower matrix rank is open in real coordinates. This lemma
also handles the empty row or column spaces. -/
theorem openRealLowerRank {D A B : Type*} [TopologicalSpace D] [Fintype A] [Fintype B]
    (M : D → Matrix A B ℝ) (h : Continuous M) (k : ℕ) : IsOpen {x | k ≤ (M x).rank} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨i,j,hij⟩ := existsRectangularMinorOfLE (M x) hx
  have hop : IsOpen {z | ((M z).submatrix i j).det ≠ 0} :=
    isOpen_ne_fun ((h.matrix_submatrix i j).matrix_det) continuous_const
  apply Filter.mem_of_superset (hop.mem_nhds hij)
  intro y hy
  have he := Matrix.rank_of_det_ne_zero hy
  rw [Fintype.card_fin] at he
  exact he.symm.le.trans ((M y).rank_submatrix_le i j)

/-- Compact stability of one actual row map, including a fixed
complementary sublist on its own compact disabled set. -/
theorem compactScalarCorankWindow (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : P → J → M → ℝ) (hf : ∀ z i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F z i))
    (hcont : ∀ i j, Continuous (fun z : P × M => atlasScalarFirst atlas b (F z.1 i) z.2 j))
    (K : Set M) (hK : IsCompact K) (p₀ : P) (k : ℕ)
    (hseed : ∀ x ∈ K, Module.finrank ℝ
      (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F p₀ i) x)).ker ≤ k) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ ∀ t ∈ V, ∀ x ∈ K, Module.finrank ℝ
      (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F t i) x)).ker ≤ k := by
  let A (z : P × M) := scalarAtlasTable atlas b (F z.1) z.2
  let U := {z : P × M | Fintype.card J-k ≤ (A z).rank}
  have hA : Continuous A := continuous_pi fun ij => continuous_pi fun i =>
    (hcont i ij.1).mul (hcont i ij.2)
  have hU : IsOpen U := openRealLowerRank A hA _
  have count (t : P) (x : M) :
      (A (t,x)).rank + Module.finrank ℝ
        (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F t i) x)).ker = Fintype.card J := by
    have h := (A (t,x)).mulVecLin.finrank_range_add_finrank_ker
    change (A (t,x)).rank + Module.finrank ℝ (scalarAtlasTable atlas b (F t) x).mulVecLin.ker = _ at h
    rw [scalarAtlasTable_kernel atlas b (F t) (hf t)] at h
    simpa [Module.finrank_pi] using h
  obtain ⟨δ,hδ,ball⟩ := compactChartParameterNeighborhood K hK (fun _ : Unit => U)
    (fun _ => hU) p₀ (fun _ x hx => by
      change Fintype.card J-k ≤ (A (p₀,x)).rank
      have he := count p₀ x
      have hk := hseed x hx
      omega)
  refine ⟨Metric.ball p₀ δ,Metric.isOpen_ball,Metric.mem_ball_self hδ,?_⟩
  intro t ht x hx
  have h := ball () (show (t,x) ∈ Metric.closedBall p₀ δ ×ˢ K from ⟨Metric.ball_subset_closedBall ht,hx⟩)
  change Fintype.card J-k ≤ (A (t,x)).rank at h
  have hh := count t x
  omega

/-- Smoothness at fixed numerical parameters and continuity of the
true derivatives jointly with those parameters. -/
def AtlasFirstFamily (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (F : W → M → ℝ) : Prop :=
  (∀ w, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F w)) ∧ ∀ j, Continuous (fun z : W × M => atlasScalarFirst atlas b (F z.1) z.2 j)

theorem AtlasFirstFamily.fixed (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) : AtlasFirstFamily atlas b (fun _ : W => f) :=
  ⟨fun _ => hf,fun j => (atlasScalarFirst_contMDiff atlas b f hf j).continuous.comp continuous_snd⟩

theorem AtlasFirstFamily.linear (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : S → W → M → ℝ) (hF : ∀ i, AtlasFirstFamily atlas b (F i)) (c : W → S → ℝ)
    (hc : ∀ i, Continuous (fun w => c w i)) :
    AtlasFirstFamily atlas b (fun w => linearMaterialPotential (c w) (fun i => F i w)) := by
  refine ⟨fun w => linearMaterialPotential_smooth _ _ (fun i => (hF i).1 w),?_⟩
  intro j
  let read (z : W × M) := ∑ i : S, c z.1 i * atlasScalarFirst atlas b (F i z.1) z.2 j
  have hread : Continuous read := continuous_finsetSum _ fun i _ =>
    ((hc i).comp continuous_fst).mul ((hF i).2 j)
  apply hread.congr
  intro z
  obtain ⟨w,x⟩ := z
  have h := congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L (atlasDirectionVector atlas b x j))
    (linearMaterialPotential_first (I := I) (c w) (fun i => F i w) (fun i => (hF i).1 w) x)
  simp only [read,atlasScalarFirst_intrinsic atlas b _ (linearMaterialPotential_smooth _ _ (fun i => (hF i).1 w)),
    atlasScalarFirst_intrinsic atlas b _ ((hF _).1 w),linearMaterialFirst,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,intrinsicScalarFirst,ContinuousLinearMap.coe_coe] at h ⊢
  exact h.symm

theorem AtlasFirstFamily.addScaled (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F G : W → M → ℝ) (hF : AtlasFirstFamily atlas b F) (hG : AtlasFirstFamily atlas b G)
    (c : W → ℝ) (hc : Continuous c) :
    AtlasFirstFamily atlas b (fun w x => F w x + c w*G w x) := by
  let rows (i : Bool) := if i then G else F
  let coeff (w : W) (i : Bool) := if i then c w else 1
  have h := AtlasFirstFamily.linear atlas b rows (fun i => by cases i <;> first | exact hF | exact hG)
    coeff (fun i => by cases i <;> first | exact continuous_const | exact hc)
  have eq : (fun w => linearMaterialPotential (coeff w) (fun i => rows i w))=
      (fun w x => F w x+c w*G w x) := by
    funext w x
    simp [linearMaterialPotential,rows,coeff,Fintype.sum_bool,add_comm]
  exact eq ▸ h

end ScalarFamilies

section RewrittenFamily

variable {P Line Point Iso Q T E H M : Type*} [PseudoMetricSpace P] [Fintype Line] [Fintype Point]
  [Fintype Iso] [Fintype Q] [Fintype T] {inc : Line → Point → Prop} [Fintype (Edge inc)]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n m q : ℕ}

/-- The coefficients of the shifted old rows and the two funded banks
may vary. All fixed smooth correction fields and cutoff products
participate in the same global differentiable family, including the
points where a cutoff vanishes to first order. -/
theorem rewrittenScalar_atlasFirstFamily (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : P → Edge inc → ℝ) (hc : ∀ e, Continuous (fun w => c w e))
    (G : FundingVertex Line Point Iso Q T m → P → M → ℝ) (hG : ∀ i, AtlasFirstFamily atlas b (G i))
    (ρ : Line → M → ℝ) (supply : Edge inc → M → ℝ) (θ : Fin 2 → M → ℝ) (bank : Fin 2 → PaidName Q T → M → ℝ)
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (hs : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply i))
    (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (hb : ∀ a i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (bank a i)) :
    ∀ j, AtlasFirstFamily atlas b (fun w => FlagStarRows.scalar layout (c w) (fun i => G i w) ρ supply θ bank j) := by
  intro j
  rcases j with (a | (e | i)) | ⟨a,j⟩
  · exact hG _
  · let line := G (.inl (.inl e.val.1))
    let pt := G (.inl (.inr (.inl e.val.2)))
    let hcorr := AtlasFirstFamily.fixed (W := P) atlas b _ ((hρ e.val.1).mul (hs e))
    have hm := AtlasFirstFamily.addScaled atlas b line pt (hG _) (hG _) (fun w => -c w e) (hc e).neg
    have h := AtlasFirstFamily.addScaled atlas b _ _ hm hcorr (fun _ => 1) continuous_const
    have eq : (fun w => FlagStarRows.scalar layout (c w) (fun i => G i w) ρ supply θ bank (.inl (.inr (.inl e)))) =
        (fun w x => (line w x+(-c w e)*pt w x)+1*(ρ e.val.1 x*supply e x)) := by
      funext w x
      change (line w x-c w e*pt w x)+ρ e.val.1 x*supply e x=_
      ring
    rw [eq]
    exact h
  · exact hG _
  · have hpaid := AtlasFirstFamily.linear atlas b (fun v => G (.inr (a,v))) (fun v => hG _) (fun _ => paidFirst (layout a) j)
      (fun _ => continuous_const)
    have corr := AtlasFirstFamily.fixed (W := P) atlas b _ ((hθ a).mul (hb a j))
    have h := AtlasFirstFamily.addScaled atlas b _ _ hpaid corr (fun _ => 1) continuous_const
    have eq : (fun w => FlagStarRows.scalar layout (c w) (fun i => G i w) ρ supply θ bank (.inr (a,j))) =
        (fun w x => linearMaterialPotential (paidFirst (layout a) j) (fun v => G (.inr (a,v)) w) x +
          1*(θ a x*bank a j x)) := by
      funext w x
      rw [one_mul]
      rfl
    rw [eq]
    exact h

/-- Vanishing of the finite coefficient kernel detects independence even
when the codomain has several presentations of its additive structure. -/
theorem finiteRowKernel_zero_iff {J₀ Y : Type*} [Fintype J₀] [AddCommMonoid Y]
    [Module ℝ Y] (r : J₀ → Y) :
    Module.finrank ℝ (Fintype.linearCombination ℝ r).ker=0 ↔ LinearIndependent ℝ r := by
  letI : AddCommGroup Y := Module.addCommMonoidToAddCommGroup ℝ
  rw [Submodule.finrank_eq_zero]
  constructor
  · intro h
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have mem : c∈(Fintype.linearCombination ℝ r).ker := by
      simpa only [LinearMap.mem_ker,Fintype.linearCombination_apply] using hc
    rw [h] at mem
    exact congrFun (show c=0 from mem) i
  · intro h
    apply bot_unique
    intro c hc
    change c=0
    funext i
    have rel : (∑ j, c j • r j)=0 := by
      simpa only [LinearMap.mem_ker,Fintype.linearCombination_apply] using hc
    exact Fintype.linearIndependent_iff.mp h c rel i

/-- One numerical region for the genuine full corank and the actual
disabled complements, with the previous fixed cutoffs, scalar fields
and material point. The geometric hypotheses concern only the seed.
They may be obtained from the rewritten graph classification. -/
theorem compactRewrittenCorankAndComplements [CompactSpace M]
    (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : P → Edge inc → ℝ) (hc : ∀ e, Continuous (fun w => c w e))
    (G : FundingVertex Line Point Iso Q T m → P → M → ℝ) (hG : ∀ i, AtlasFirstFamily atlas b (G i))
    (ρ : Line → M → ℝ) (supply : Edge inc → M → ℝ) (θ : Fin 2 → M → ℝ) (bank : Fin 2 → PaidName Q T → M → ℝ)
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (hs : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply i))
    (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (hb : ∀ a i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (bank a i))
    (name : Fin q ≃ FullName (Name inc Iso) Q T) (disabled : Fin 2 → Set M) (hD : ∀ a, IsClosed (disabled a))
    (w₀ : P) :
    let F w i := FlagStarRows.scalar layout (c w) (fun i => G i w) ρ supply θ bank (name i)
    let sq w x i := intrinsicScalarSquare (I := I) (F w i) x
    let ok w := (∀ x, Module.finrank ℝ (Fintype.linearCombination ℝ (sq w x)).ker ≤ 1) ∧
      ∀ a, ∀ x ∈ disabled a, LinearIndependent ℝ (fun j : {i : Fin q // i ∉ fundedPositions name a} => sq w x j.val)
    ok w₀ → ∃ U : Set P, IsOpen U ∧ w₀ ∈ U ∧ ∀ w ∈ U, ok w := by
  intro F sq ok hseed
  have hFam (i : Fin q) : AtlasFirstFamily atlas b (fun w => F w i) :=
    rewrittenScalar_atlasFirstFamily atlas b layout c hc G hG ρ supply θ bank hρ hs hθ hb (name i)
  obtain ⟨V,hV,hwV,hglobal⟩ := compactScalarCorankWindow atlas b F (fun w i => (hFam i).1 w)
    (fun i => (hFam i).2) univ isCompact_univ w₀ 1 (fun x _ => hseed.1 x)
  let S (a : Fin 2) := (fundedPositions name a)ᶜ
  have each (a : Fin 2) : ∃ U : Set P, IsOpen U ∧ w₀ ∈ U ∧ ∀ w ∈ U, ∀ x ∈ disabled a,
      LinearIndependent ℝ (fun j : S a => sq w x j.val) := by
    let G₀ (w : P) (j : S a) := F w j.val
    have iffLI (w : P) (x : M) : Module.finrank ℝ (Fintype.linearCombination ℝ (fun j : S a => sq w x j.val)).ker ≤ 0 ↔
        LinearIndependent ℝ (fun j : S a => sq w x j.val) := by
      rw [Nat.le_zero]
      exact finiteRowKernel_zero_iff _
    obtain ⟨U,hU,hwU,hm⟩ := compactScalarCorankWindow atlas b G₀ (fun w j => (hFam j.val).1 w)
      (fun j => (hFam j.val).2) (disabled a) (hD a).isCompact w₀ 0 (fun x hx => (iffLI _ _).2 (hseed.2 a x hx))
    exact ⟨U,hU,hwU,fun w hw x hx => (iffLI _ _).1 (hm w hw x hx)⟩
  choose U hU hmU hcomp using each
  refine ⟨V ∩ ⋂ a, U a,hV.inter (isOpen_iInter_of_finite hU),⟨hwV,mem_iInter.mpr hmU⟩,?_⟩
  intro w hw
  exact ⟨fun x => hglobal w hw.1 x (mem_univ _),fun a => hcomp a w (mem_iInter.mp hw.2 a)⟩

end RewrittenFamily

section Physical

variable {U L B J E H M : Type*} [Fintype U] [Fintype L] [Fintype B] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n : ℕ}

def characterReadingMatrix (w : CharacterNumbers n U L B) :
    Matrix (RegisteredNames (CharacterLine n) B B J) (RegisteredInputs L L U J) ℝ :=
  registerCoefficientMatrix (fun i j => w (.inl (i,j))) (fun i j => w (.inr (.inl (i,j))))
    (fun i j => w (.inr (.inr (.inl (i,j))))) (fun i j => w (.inr (.inr (.inr (.inl (i,j))))))
    (fun i j => w (.inr (.inr (.inr (.inr (i,j))))))

theorem continuous_characterReadingMatrix (i : RegisteredNames (CharacterLine n) B B J)
    (j : RegisteredInputs L L U J) : Continuous (fun w : CharacterNumbers n U L B => characterReadingMatrix w i j) := by
  rcases i with i | (i | (i | i)) <;> rcases j with j | (j | (j | j)) <;>
    simp only [characterReadingMatrix,registerCoefficientMatrix,Sum.elim_inl,Sum.elim_inr] <;>
    first | exact continuous_const | exact continuous_apply _

/-- The elementary ambient scalar fields of the compact-window theorem
are exactly the registered scalar fields of the input named spray. -/
def numericalScalar (w : CharacterNumbers n U L B) (atoms : RegisteredInputs L L U J → M → ℝ)
    (i : RegisteredNames (CharacterLine n) B B J) : M → ℝ :=
  linearMaterialPotential (characterReadingMatrix w i) atoms

theorem numericalScalar_registered {N : Type*} [Fintype N] (raw : N → M → ℝ)
    (inputs : RegisteredInputs L L U J ↪ N) (w : CharacterNumbers n U L B)
    (i : RegisteredNames (CharacterLine n) B B J) :
    numericalScalar w (fun j => raw (inputs j)) i =
      registeredScalarFields (fun i j => w (.inl (i,j))) (fun i j => w (.inr (.inl (i,j))))
        (fun s => w (.inr (.inr s))) inputs raw i := by
  funext x
  let F (j : RegisteredInputs L L U J) (_ : Fin 1) := raw (inputs j) x
  let oL : Matrix (CharacterLine n) L ℝ := fun i j => w (.inl (i,j))
  let oR : Matrix (CharacterLine n) L ℝ := fun i j => w (.inr (.inl (i,j)))
  let oU : Matrix (CharacterLine n) U ℝ := fun i j => w (.inr (.inr (.inl (i,j))))
  let left : Matrix B L ℝ := fun i j => w (.inr (.inr (.inr (.inl (i,j)))))
  let right : Matrix B L ℝ := fun i j => w (.inr (.inr (.inr (.inr (i,j)))))
  have h := congrFun (congrFun (registerCoefficientMatrix_mul (n := 1) oL oR oU left right F) i) 0
  let A₀ : Matrix (RegisteredNames (CharacterLine n) B B J) (RegisteredInputs L L U J) ℝ :=
    characterReadingMatrix w
  have col := registeredScalarRead_column oL oR (fun t => w (.inr (.inr t))) i F 0
  have value := congrFun (congrFun (registeredSampleMap_apply oL oR oU left right F) i) 0
  change (∑ j, A₀ i j*F j 0)=registeredScalarRead oL oR (fun t => w (.inr (.inr t))) i (fun j => F j 0)
  exact h.trans (value.symm.trans col.symm)

theorem numericalScalar_atlasFirstFamily {S : Type*} [TopologicalSpace S] (atlas : FiniteJetAtlas I M)
    (b : Module.Basis (Fin n) ℝ E) (read : S → CharacterNumbers n U L B) (hr : Continuous read)
    (atom : RegisteredInputs L L U J → M → ℝ) (ha : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (atom i))
    (i : RegisteredNames (CharacterLine n) B B J) :
    AtlasFirstFamily atlas b (fun w => numericalScalar (read w) atom i) :=
  AtlasFirstFamily.linear atlas b (fun i (_ : S) => atom i) (fun i => AtlasFirstFamily.fixed atlas b _ (ha i))
    (fun w => characterReadingMatrix (read w) i) (fun j => (continuous_characterReadingMatrix i j).comp hr)

end Physical

section Scale

variable {Line Point Iso Q T M : Type*} [Fintype Line] [Fintype Point] [Fintype Iso] [Fintype Q] [Fintype T]
  {inc : Line → Point → Prop} [Fintype (Edge inc)] {m : ℕ}

/-- The multiplier of each actual held scalar when its elementary
characters are replaced by their integer numerators. -/
def heldScalarScale (s : Line → ℝ) (d : Fin 2 → ℝ) : FullName (Name inc Iso) Q T → ℝ
  | .inl (.inl _) => 1
  | .inl (.inr (.inl e)) => s e.val.1
  | .inl (.inr (.inr _)) => 1
  | .inr (a,_) => d a

def vertexScalarScale (s : Line → ℝ) (d : Fin 2 → ℝ) : FundingVertex Line Point Iso Q T m → ℝ
  | .inl (.inl l) => s l
  | .inl (.inr _) => 1
  | .inr (a,_) => d a

/-- The literal unnormalized old shift and both independently scaled
supplementary lists produce exactly the corresponding scalar multiple
of the entire actual smooth rewritten row. The cutoff is untouched. -/
theorem rewrittenScalar_scaled (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (G : FundingVertex Line Point Iso Q T m → M → ℝ) (ρ : Line → M → ℝ) (supply : Edge inc → M → ℝ)
    (θ : Fin 2 → M → ℝ) (bank : Fin 2 → PaidName Q T → M → ℝ) (s : Line → ℝ) (d : Fin 2 → ℝ)
    (j : FullName (Name inc Iso) Q T) :
    FlagStarRows.scalar layout (fun e => s e.val.1*c e) (fun i x => vertexScalarScale s d i*G i x)
      ρ (fun e x => s e.val.1*supply e x) θ (fun a j x => d a*bank a j x) j =
    fun x => heldScalarScale s d j * FlagStarRows.scalar layout c G ρ supply θ bank j x := by
  funext x
  rcases j with (a | (e | i)) | ⟨a,j⟩
  · simp [FlagStarRows.scalar,rewrittenFundedScalar,fundedOldPotential,heldScalarScale,vertexScalarScale]
  · simp [FlagStarRows.scalar,FlagStarRows.edgeScalar,fundedOldPotential,heldScalarScale,vertexScalarScale]
    ring
  · simp [FlagStarRows.scalar,rewrittenFundedScalar,fundedOldPotential,heldScalarScale,vertexScalarScale]
  · simp only [FlagStarRows.scalar,rewrittenFundedScalar,fundedPaidPotential,linearMaterialPotential,heldScalarScale,
      vertexScalarScale,Pi.add_apply,Pi.mul_apply,mul_add,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · ring

end Scale

section RowScales

variable {J E H M : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

theorem intrinsicSquare_const_mul (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (s : ℝ) (x : M) :
    intrinsicScalarSquare (I := I) (fun y => s*f y) x = s^2 • intrinsicScalarSquare (I := I) f x := by
  have h := linearMaterialPotential_first (I := I) (fun _ : Unit => s) (fun _ => f) (fun _ => hf) x
  have eq : linearMaterialPotential (fun _ : Unit => s) (fun _ => f)=fun y => s*f y := by
    funext y
    simp [linearMaterialPotential]
  rw [eq] at h
  simp [linearMaterialFirst] at h
  ext u v
  simp only [intrinsicScalarSquare,h,LinearMap.smulRight_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

/-- Rowwise nonzero constants preserve the full relation dimension
exactly, for any sublist, including each fixed funding complement. -/
theorem scaledRowKernel_finrank {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (s : J → ℝ) (hs : ∀ i, s i ≠ 0) (r : J → V) :
    Module.finrank ℝ (Fintype.linearCombination ℝ (fun j => s j • r j)).ker =
    Module.finrank ℝ (Fintype.linearCombination ℝ r).ker := by
  let K := (Fintype.linearCombination ℝ (fun j => s j • r j)).ker
  let K' := (Fintype.linearCombination ℝ r).ker
  have eq (u : J → ℝ) : Fintype.linearCombination ℝ (fun j => s j • r j) u =
      Fintype.linearCombination ℝ r (fun j => u j*s j) := by simp [Fintype.linearCombination_apply,mul_smul]
  let e : K ≃ₗ[ℝ] K' := {
    toFun := fun u => ⟨fun j => u.val j*s j,(eq u.val).symm.trans u.property⟩
    invFun := fun u => ⟨fun j => u.val j/s j,by
      change Fintype.linearCombination ℝ (fun j => s j • r j) _ = 0
      rw [eq]
      simpa [hs] using u.property⟩
    left_inv := fun u => Subtype.ext (funext fun j => mul_div_cancel_right₀ _ (hs j))
    right_inv := fun u => Subtype.ext (funext fun j => div_mul_cancel₀ _ (hs j))
    map_add' := fun u v => Subtype.ext (funext fun j => add_mul _ _ _)
    map_smul' := fun c u => Subtype.ext (funext fun j => mul_assoc _ _ _) }
  exact e.finrank_eq

end RowScales

section IntegerJoint

variable {n : ℕ} {B L U Mark : Type*} [Fintype B] [Fintype L] [Fintype U] [Fintype Mark]

abbrev PhysicalShift (n : ℕ) (pos : 0 < n) := RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → ℝ

/-- The restored shift is elected jointly with the numeric matrices.
The open region may couple every old, paid and directed-shift entry.
This is essential when retaining a corank or funding margin. -/
theorem electIntegerCharactersAndShiftInRegion {pos : 0 < n}
    (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark B ℚ) (Nmin : Fin 2 → ℕ)
    (V : Set (CharacterNumbers n U L B × PhysicalShift n pos)) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ z : SparseIntegerCharacters n pos B L Mark T Nmin, (z.normalized axis,z.normalizedShift) ∈ V := by
  let Pair := MasterRealArrays (fun _ : Fin 2 => B) (fun _ => Mark) (fun _ => L)
  let pull (y : OldRealArray n × Pair × PhysicalShift n pos) := (packCharacterNumbers axis y.1 y.2.1.1,y.2.2)
  let W := pull ⁻¹' V
  have hW : IsOpen W := hV.preimage (((continuous_packCharacterNumbers (B := B) axis).comp
    (continuous_fst.prodMk (continuous_fst.comp (continuous_fst.comp continuous_snd)))).prodMk
    (continuous_snd.comp continuous_snd))
  obtain ⟨⟨w,s⟩,hw⟩ := hne
  obtain ⟨⟨old,basic⟩,he⟩ := packCharacterNumbers_surjective axis w
  have hseed : HasNumericalSeed n T W := by
    refine ⟨old,basic,s,?_⟩
    change (packCharacterNumbers axis old basic,s) ∈ V
    change packCharacterNumbers axis old basic=w at he
    rwa [he]
  obtain ⟨N₁,N₂,A,N,a,b,z,c,h₁,h₂,hA,hN,hm,hexact,hrest,hc,hp⟩ :=
    electInFiniteOldPlane pos T W hW hseed Nmin
  exact ⟨⟨N₁,N₂,A,N,a,b,z,c,⟨h₁,h₂⟩,hA,hN,hexact,hrest,hc,hp⟩,hm⟩

end IntegerJoint

section MaterialElection

variable {Iso U L Mark N E H M : Type*} [Fintype Iso] [Fintype U] [Fintype L] [Fintype Mark] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [CompactSpace M] {n q v p : ℕ}

local instance rewrittenIntegerPoints (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance rewrittenIntegerFlags (n : ℕ) (pos : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

/-- Interpret the numerical table as exactly the old, paid and
independent material fields in their physical names. -/
def characterPhysicalFields (w : CharacterNumbers n U L (Bank n))
    (raw : RawNames n Iso L L U → M → ℝ) (i : PhysicalVertices n Iso) : M → ℝ :=
  numericalScalar w raw (channel i)

private def characterRowScale {A₀ B₀ J₀ : Type*} (s : CharacterLine n → ℝ) (l r : ℝ) :
    RegisteredNames (CharacterLine n) A₀ B₀ J₀ → ℝ :=
  Sum.elim s (Sum.elim (fun _ => l) (Sum.elim (fun _ => r) (fun _ => 1)))

private theorem characterReading_stretch {B₀ J₀ : Type*} [Fintype B₀] [Fintype J₀]
    (w : CharacterNumbers n U L B₀) (s : CharacterLine n → ℝ) (l r : ℝ)
    (i : RegisteredNames (CharacterLine n) B₀ B₀ J₀) (j : RegisteredInputs L L U J₀) :
    characterReadingMatrix (stretchNumbers w s l r) i j=characterRowScale s l r i*characterReadingMatrix w i j := by
  rcases i with i | (i | (i | i)) <;> rcases j with j | (j | (j | j)) <;>
    simp only [characterReadingMatrix,registerCoefficientMatrix,stretchNumbers,characterRowScale,Sum.elim_inl,
      Sum.elim_inr,Pi.zero_apply,zero_mul,mul_zero,one_mul] <;> first | rfl | exact mul_comm _ _

private theorem numericalScalar_stretch {B₀ J₀ : Type*} [Fintype B₀] [Fintype J₀]
    (w : CharacterNumbers n U L B₀) (s : CharacterLine n → ℝ) (l r : ℝ)
    (F : RegisteredInputs L L U J₀ → M → ℝ) (i : RegisteredNames (CharacterLine n) B₀ B₀ J₀) (x : M) :
    numericalScalar (stretchNumbers w s l r) F i x=characterRowScale s l r i*numericalScalar w F i x := by
  unfold numericalScalar linearMaterialPotential
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [characterReading_stretch,mul_assoc]

private theorem physicalRowScale (s : CharacterLine n → ℝ) (d : Fin 2 → ℝ) (i : PhysicalVertices n Iso) :
    characterRowScale s (d 0) (d 1) (channel i)=vertexScalarScale s d i := by
  rcases i with (i | i) | ⟨a,i⟩
  · rfl
  · rfl
  · by_cases h : a=0
    · subst a
      rfl
    · have eq : a=1 := by omega
      subst a
      rfl

theorem characterPhysicalFields_integer {pos : 0 < n} {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) L Mark T Nmin) (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20))
    (raw : RawNames n Iso L L U → M → ℝ) (i : PhysicalVertices n Iso) :
    characterPhysicalFields (z.integerRead axis) raw i = fun x =>
      vertexScalarScale (oldBatchScale z.oldScale₁ z.oldScale₂) (fun a => (z.masterScale a : ℝ)) i *
      characterPhysicalFields (z.normalized axis) raw i x := by
  funext x
  rw [z.integerRead_stretch]
  let s : CharacterLine n → ℝ := oldBatchScale z.oldScale₁ z.oldScale₂
  let d (a : Fin 2) : ℝ := z.masterScale a
  have h := numericalScalar_stretch (z.normalized axis) s (d 0) (d 1) raw (channel i) x
  rw [physicalRowScale s d i] at h
  exact h

def rewrittenRowsGood {pos : 0 < n} (F : Fin q → M → ℝ) (name : Fin q ≃ FullPositions n pos Iso)
    (disabled : Fin 2 → Set M) : Prop :=
  (∀ x, Module.finrank ℝ (Fintype.linearCombination ℝ (fun j => intrinsicScalarSquare (I := I) (F j) x)).ker ≤ 1) ∧
  ∀ a, ∀ x ∈ disabled a, LinearIndependent ℝ
    (fun j : {i : Fin q // i ∉ fundedPositions name a} => intrinsicScalarSquare (I := I) (F j.val) x)

private theorem intrinsicScaledKernel {J₀ : Type*} [Fintype J₀]
    (F : J₀ → M → ℝ) (hf : ∀ j,ContMDiff I 𝓘(ℝ,ℝ) ∞ (F j)) (s : J₀ → ℝ)
    (hs : ∀ j,s j≠0) (x : M) :
    Module.finrank ℝ (Fintype.linearCombination ℝ (fun j => intrinsicScalarSquare (I := I) (fun y => s j*F j y) x)).ker =
      Module.finrank ℝ (Fintype.linearCombination ℝ (fun j => intrinsicScalarSquare (I := I) (F j) x)).ker := by
  let b := fun j => intrinsicScalarSquare (I := I) (F j) x
  have eq : (fun j => intrinsicScalarSquare (I := I) (fun y => s j*F j y) x)=(fun j => s j^2 • b j) :=
    funext (fun j => intrinsicSquare_const_mul (I := I) (F j) (hf j) (s j) x)
  rw [eq]
  exact scaledRowKernel_finrank (fun j => s j^2) (fun j => pow_ne_zero 2 (hs j)) b

theorem rewrittenRowsGood_scale {pos : 0 < n} (F : Fin q → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F j))
    (s : Fin q → ℝ) (hs : ∀ j, s j ≠ 0) (name : Fin q ≃ FullPositions n pos Iso) (disabled : Fin 2 → Set M)
    (h : rewrittenRowsGood (I := I) F name disabled) :
    rewrittenRowsGood (I := I) (fun i x => s i*F i x) name disabled := by
  constructor
  · intro x
    exact (intrinsicScaledKernel F hf s hs x).le.trans (h.1 x)
  · intro a x hx
    let J₀ := {i : Fin q // i ∉ fundedPositions name a}
    apply (finiteRowKernel_zero_iff _).mp
    have eq := intrinsicScaledKernel (fun j : J₀ => F j.val) (fun j => hf j.val)
      (fun j => s j.val) (fun j => hs j.val) x
    exact eq.trans ((finiteRowKernel_zero_iff _).mpr (h.2 a x hx))

/-- On a genuine common material seed, intersect all sparse graph
windows with the full-corank and both closed-complement windows before
running the integer election. The statement uses the physical rows
with unnormalized integer coefficients and the correspondingly restored
shifts and supplementary fields. -/
theorem electIntegerRewrittenRowsOnSameMaterial (C Δ : ℕ) (pos : 0 < n)
    (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (e : Fin v ≃ PhysicalVertices n Iso) (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (names : RawNames n Iso L L U ↪ N) (t : Fin p → ℝ)
    (num : CharacterNumbers n U L (Bank n)) (c : PhysicalShift n pos)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (ρ : CharacterLine n → M → ℝ) (supply : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → M → ℝ)
    (θ : Fin 2 → M → ℝ) (bank : Fin 2 → PaidName (Quints n) (Triples n) → M → ℝ)
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (hs : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply i))
    (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (hb : ∀ a i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (bank a i))
    (name : Fin q ≃ FullPositions n pos Iso) (disabled : Fin 2 → Set M) (hD : ∀ a, IsClosed (disabled a))
    (V : Set (CharacterNumbers n U L (Bank n) × PhysicalShift n pos)) (hV : IsOpen V) (hv : (num,c) ∈ V) :
    let atoms := fun i => affineGlobalField atlas f₀ (coords t) (names i)
    let read (k : atlas.centers) (x : E) := affineRestrictedElementaryReadings atlas f₀ b names
      (Equiv.refl (Fin n)).toEmbedding (k : M) (coords t,x)
    let F w shifts es bs := fun i => FlagStarRows.scalar layout shifts (characterPhysicalFields w atoms) ρ es θ bs (name i)
    (∀ (k : atlas.centers) x, x ∈ (extChartAt I (k : M)).target → ∀ g : SparseStarMenu n v C Δ,
      realTwoComplexSixteen g.val (realSparseMaterialColumns (e.trans channel) num (read k x))) →
    rewrittenRowsGood (I := I) (F num c supply bank) name disabled →
    ∃ z : SparseIntegerCharacters n pos (Bank n) L Mark T Nmin, (z.normalized axis,z.normalizedShift) ∈ V ∧
      rewrittenRowsGood (I := I) (F (z.integerRead axis) z.actualShift
        (fun j x => oldBatchScale z.oldScale₁ z.oldScale₂ j.val.1 * supply j x)
        (fun a j x => (z.masterScale a : ℝ)*bank a j x)) name disabled ∧
      ∀ x : M, ∃ k : atlas.centers, x ∈ (extChartAt I (k : M)).source ∧
        ∀ g : SparseStarMenu n v C Δ, ∀ a ≥ n-2, ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a →
          sampledGraphNullity g.val (H₀*actualSparseColumns (e.trans channel) (z.integerRead axis) (read k (extChartAt I (k : M) x))) ≤
            16*(Δ+1) := by
  intro atoms read F hsp hseed
  let W := CharacterNumbers n U L (Bank n) × PhysicalShift n pos
  have hat (i : RawNames n Iso L L U) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (atoms i) :=
    (hf (names i)).add (finiteJetField_contMDiff atlas (coords t) (names i))
  let G (i : PhysicalVertices n Iso) (w : W) := characterPhysicalFields w.1 atoms i
  have hG (i) : AtlasFirstFamily atlas b (G i) := numericalScalar_atlasFirstFamily atlas b
    (fun w : W => w.1) continuous_fst atoms hat (channel i)
  let sh (w : W) := w.2
  have hc (j) : Continuous (fun w : W => sh w j) := (continuous_apply j).comp continuous_snd
  have hsFam := rewrittenScalar_atlasFirstFamily atlas b layout sh hc G hG ρ supply θ bank hρ hs hθ hb
  obtain ⟨V₀,hV₀,h₀,hfull⟩ := compactRewrittenCorankAndComplements atlas b layout sh hc G hG
    ρ supply θ bank hρ hs hθ hb name disabled hD (num,c) hseed
  obtain ⟨K,hK,hsrc,hcover⟩ := compactSparseAtlasCores atlas
  have each (j : atlas.centers) := numericalSparseCoreNeighborhood C Δ atlas f₀ hf b names (e.trans channel)
    (j : M) (K j) (hK j) (hsrc j) (coords t) num (fun x hx => hsp j _
      ((extChartAt I (j : M)).map_source (hsrc j hx)))
  choose U hopen hmem works using each
  let region : Set W := (V ∩ V₀) ∩ Prod.fst ⁻¹' (⋂ j, U j)
  have hregion : IsOpen region := (hV.inter hV₀).inter ((isOpen_iInter_of_finite hopen).preimage continuous_fst)
  obtain ⟨z,hz⟩ := electIntegerCharactersAndShiftInRegion (pos := pos) axis T Nmin region hregion
    ⟨(num,c),⟨⟨hv,h₀⟩,mem_iInter.mpr hmem⟩⟩
  let w' := z.normalized axis
  let s : CharacterLine n → ℝ := oldBatchScale z.oldScale₁ z.oldScale₂
  let d (a : Fin 2) : ℝ := z.masterScale a
  let scale (i : Fin q) := heldScalarScale s d (name i)
  have hscl (i) : scale i ≠ 0 := by
    rcases h : name i with (a | (j | k)) | ⟨a,k⟩
    · simp [scale,h,heldScalarScale]
    · simpa [scale,h,heldScalarScale,s] using (oldBatchScale_pos z.oldPositive.1 z.oldPositive.2 j.val.1).ne'
    · simp [scale,h,heldScalarScale]
    · simpa [scale,d,h,heldScalarScale] using (z.masterPositive a).1.ne'
  have restore : z.actualShift = fun j => s j.val.1*z.normalizedShift j := funext z.restored
  have vf : characterPhysicalFields (z.integerRead axis) atoms = fun i x =>
      vertexScalarScale s d i*characterPhysicalFields w' atoms i x := funext (characterPhysicalFields_integer z axis atoms)
  have heq : F (z.integerRead axis) z.actualShift (fun j x => s j.val.1*supply j x) (fun a j x => d a*bank a j x) =
      fun i x => scale i * F w' z.normalizedShift supply bank i x := by
    dsimp only [F]
    rw [vf,restore]
    funext i
    exact rewrittenScalar_scaled layout z.normalizedShift (characterPhysicalFields w' atoms) ρ supply θ bank s d (name i)
  refine ⟨z,hz.1.1,?_,?_⟩
  · rw [heq]
    exact rewrittenRowsGood_scale _ (fun i => (hsFam (name i)).1 (w',z.normalizedShift))
      scale hscl name disabled (hfull (w',z.normalizedShift) hz.1.2)
  · intro x
    obtain ⟨j,hj⟩ := hcover x
    refine ⟨j,hsrc j hj,?_⟩
    intro g a ha H₀ hr
    exact (z.integerNullity_le_normalized axis (e.trans channel) g.val H₀ _).trans
      (works j w' (mem_iInter.mp hz.2 j) x hj g a ha H₀ hr)

end MaterialElection

end CriticalEmbedding.Coefficients
