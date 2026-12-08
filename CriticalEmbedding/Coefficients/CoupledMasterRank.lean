import CriticalEmbedding.Coefficients.CoupledFundedInertia

/-! Full-rank openness for the solved measuring potentials. It is imposed
on the original compact paid torus and the complete closed pulse range
of the chosen integer candidate. The same interval also pays all
physical fifth-slot returns and the native stress floors. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Bundle Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {Site Color E H M Mark : Type*} [Fintype Site] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [TopologicalSpace Mark] [CompactSpace Mark] {n m k q : ℕ}

private theorem independent_read_matrix_rank {B V : Type*} [Fintype B]
    [AddCommMonoid V] [Module ℝ V] (row : Fin q → V) (read : V →ₗ[ℝ] (B → ℝ))
    (injective : Function.Injective read) (A : Matrix B (Fin q) ℝ)
    (columns : ∀ i, read (row i) = A.col i) : LinearIndependent ℝ row ↔ q ≤ A.rank := by
  have preserves (w : Fin q → ℝ) :
      (∑ i, w i • row i) = 0 ↔ (∑ i, w i • A.col i) = 0 := by
    calc
      _ ↔ read (∑ i, w i • row i) = read 0 := injective.eq_iff.symm
      _ ↔ _ := by simp only [map_sum,map_smul,map_zero,columns]
  have co : LinearIndependent ℝ row ↔ LinearIndependent ℝ A.col := by
    constructor
    · intro independent
      apply Fintype.linearIndependent_iff.mpr
      intro w hw
      exact Fintype.linearIndependent_iff.mp independent w ((preserves w).mpr hw)
    · intro independent
      apply Fintype.linearIndependent_iff.mpr
      intro w hw
      exact Fintype.linearIndependent_iff.mp independent w ((preserves w).mp hw)
  rw [co,linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin]
  change q = Module.finrank ℝ (Submodule.span ℝ (range A.col)) ↔ q ≤ A.rank
  rw [← Matrix.rank_eq_finrank_span_cols]
  exact ⟨fun h => h.le,fun h => le_antisymm h (by simpa only [Fintype.card_fin] using A.rank_le_card_width)⟩

private theorem chart_rows_rank {X : Type*} [AddCommGroup X] [Module ℝ X] (β : Module.Basis (Fin n) ℝ X)
    (Γ : Fin q → X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (A : Matrix (Fin n × Fin n) (Fin q) ℝ)
    (ident : ∀ i s t, A (s,t) i = Γ i (β s) (β t)) :
    LinearIndependent ℝ Γ ↔ q ≤ A.rank := by
  let read : (X →ₗ[ℝ] X →ₗ[ℝ] ℝ) →ₗ[ℝ] (Fin n × Fin n → ℝ) := {
    toFun := fun B j => B (β j.1) (β j.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective read := by
    intro Z Y h
    apply β.ext
    intro i
    apply β.ext
    intro j
    exact congrFun h (i,j)
  have same (i) : read (Γ i) = A.col i := funext fun z => (ident i z.1 z.2).symm
  exact independent_read_matrix_rank Γ read hinj A same

theorem primaryHessian_circle_continuous {Z : Type*} [TopologicalSpace Z] (u v : Z → Real.Angle)
    (hu : Continuous u) (hv : Continuous v) (i j : Fin 2) :
    Continuous (fun z => primaryHessian (u z).toReal (v z).toReal i j) := by
  have he (z : Z) : Real.cos ((u z).toReal+(v z).toReal) = (u z+v z).cos := by
    rw [← Real.Angle.cos_coe,Real.Angle.coe_add,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
  have hs := Real.Angle.continuous_cos.comp (hu.add hv)
  have hu' := Real.Angle.continuous_cos.comp hu
  have hv' := Real.Angle.continuous_cos.comp hv
  fin_cases i <;> fin_cases j <;> simp [primaryHessian,he,Real.Angle.cos_toReal] <;>
    first | exact hs.neg.sub hu' | exact hs.neg.sub hv' | exact hs.neg | exact hs.neg.sub continuous_const

private def masterReadMatrix (recv : Fin q → Fin 2) (diag amp : Fin q → ℝ) (δ : ℝ)
    (C : Matrix (Fin k) (Fin m) ℝ) (code : Fin q → Fin m → ℝ)
    (hes : Fin 2 → Fin k → Fin 2 → Fin 2 → ℝ) (old : Fin q → Fin n → ℝ)
    (pub : Fin 2 → Fin k → Fin 2 → Fin n → ℝ) : Matrix (Fin n × Fin n) (Fin q) ℝ :=
  fun j i => diag i * (old i j.1 * old i j.2) +
    (δ * amp i) * ∑ g, C.mulVec (code i) g * ∑ p, ∑ l,
      hes (recv i) g p l * (pub (recv i) g p j.1 * pub (recv i) g l j.2)

private theorem masterReadMatrix_continuousAt {Z : Type*} [TopologicalSpace Z] (z : Z)
    (recv : Fin q → Fin 2) (diag amp : Z → Fin q → ℝ) (δ : ℝ)
    (C : Matrix (Fin k) (Fin m) ℝ) (code : Fin q → Fin m → ℝ)
    (hes : Z → Fin 2 → Fin k → Fin 2 → Fin 2 → ℝ) (old : Z → Fin q → Fin n → ℝ)
    (pub : Z → Fin 2 → Fin k → Fin 2 → Fin n → ℝ)
    (hd : ∀ i, ContinuousAt (fun v => diag v i) z)
    (ha : ∀ i, ContinuousAt (fun v => amp v i) z)
    (hh : ∀ a g p l, ContinuousAt (fun v => hes v a g p l) z)
    (hF : ∀ i s, ContinuousAt (fun v => old v i s) z)
    (hG : ∀ a g l s, ContinuousAt (fun v => pub v a g l s) z) :
    ContinuousAt (fun v => masterReadMatrix recv (diag v) (amp v) δ C code (hes v) (old v) (pub v)) z := by
  apply continuousAt_pi.mpr
  intro j
  apply continuousAt_pi.mpr
  intro i
  apply ContinuousAt.add ((hd i).mul ((hF i j.1).mul (hF i j.2)))
  apply ContinuousAt.mul (continuousAt_const.mul (ha i))
  apply tendsto_finsetSum
  intro g _
  apply ContinuousAt.mul continuousAt_const
  apply tendsto_finsetSum
  intro p _
  apply tendsto_finsetSum
  intro l _
  exact (hh _ g p l).mul ((hG _ g p j.1).mul (hG _ g l j.2))

private theorem masterReadMatrix_independent (x : M) (β : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (F : Fin q → M → ℝ) (G : Fin 2 → Fin k → Fin 2 → M → ℝ)
    (recv : Fin q → Fin 2) (diag amp : Fin q → ℝ) (δ : ℝ) (C : Matrix (Fin k) (Fin m) ℝ)
    (code : Fin q → Fin m → ℝ) (τ φ : Fin 2 → Fin k → ℝ) (old : Fin q → Fin n → ℝ)
    (pub : Fin 2 → Fin k → Fin 2 → Fin n → ℝ)
    (oldRead : ∀ i s, old i s = intrinsicScalarFirst (I := I) (F i) x (β s))
    (pubRead : ∀ a g l s, pub a g l s = intrinsicScalarFirst (I := I) (G a g l) x (β s)) :
    LinearIndependent ℝ (intrinsicMasterRows (I := I) F G recv diag amp δ C code τ φ x) ↔
      q ≤ (masterReadMatrix recv diag amp δ C code
        (fun a g => primaryHessian (τ a g) (φ a g)) old pub).rank := by
  apply chart_rows_rank β
  intro i s t
  simp only [masterReadMatrix,intrinsicMasterRows,intrinsicScalarSquare,groupTensor,
    LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
    smul_eq_mul,oldRead,pubRead]
  all_goals rfl

private theorem compact_mark_rank_interval {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (good : ℝ × Z → Prop) (n₁ q₁ : ℕ) (seed : ∀ y : Z, good ((0 : ℝ),y))
    (charts : ∀ y : Z, ∃ A : ℝ × Z → Matrix (Fin n₁ × Fin n₁) (Fin q₁) ℝ,
      ContinuousAt A ((0 : ℝ),y) ∧ ∀ᶠ z in 𝓝 ((0 : ℝ),y), good z ↔ q₁ ≤ (A z).rank) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ε : ℝ, |ε| ≤ r₀ → ∀ y : Z, good (ε,y) := by
  let openSet := interior {z : ℝ × Z | good z}
  have inside (y : Z) : ((0 : ℝ),y) ∈ openSet := by
    obtain ⟨A,cont,chartsAt⟩ := charts y
    have rank := chartsAt.self_of_nhds.mp (seed y)
    have openRank := openRealLowerRank (id : Matrix (Fin n₁ × Fin n₁) (Fin q₁) ℝ → _) continuous_id q₁
    have localRank := cont.preimage_mem_nhds (openRank.mem_nhds rank)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [chartsAt,localRank] with z chart above
    exact chart.mpr above
  obtain ⟨r₀,hr₀,ball⟩ := compactChartParameterNeighborhood (univ : Set Z) isCompact_univ
    (fun _ : Unit => openSet) (fun _ => isOpen_interior) (0 : ℝ) (fun _ y _ => inside y)
  exact ⟨r₀,hr₀,fun ε hε y => interior_subset (ball ()
    ⟨by simpa [Metric.mem_closedBall,Real.dist_eq] using hε,mem_univ y⟩)⟩

/-- A single positive interval preserves genuine full rank for every
material mark with its own torus phases. The jointly smooth local
inverse supplies the partial derivatives used in the argument. -/
theorem coupled_master_rank_interval (A : MeasuringLayout Site Color (Fin q))
    (sw : Site → M → ℝ) (hsw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (sw i))
    (base : M → Fin q → ℝ) (hb : ContMDiff I 𝓘(ℝ,Fin q → ℝ) ∞ base)
    (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot)
    (pub : Fin 2 → Fin k → Fin 2 → M → ℝ) (hpub : ∀ a g j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (pub a g j))
    (recv : Fin q → Fin 2) (diag : Mark → Fin q → ℝ) (hd : ∀ i, Continuous (fun y => diag y i))
    (amp : Fin q → M → ℝ) (hamp : ∀ i, Continuous (amp i))
    (δ : ℝ) (C : Matrix (Fin k) (Fin m) ℝ) (code : Fin q → Fin m → ℝ)
    (angles : Fin 2 → Fin k → Fin 2 → Mark → Real.Angle) (ha : ∀ a g j, Continuous (angles a g j)) :
    let τ := fun y a g => (angles a g 0 y).toReal
    let φ := fun y a g => (angles a g 1 y).toReal
    let Γ := fun ε y => intrinsicMasterRows (I := I) (fun i x => solvedScalarFamily A sw base ε x i)
      pub recv (diag y) (fun i => amp i (foot y)) δ C code (τ y) (φ y) (foot y)
    (∀ y : Mark, LinearIndependent ℝ (Γ 0 y)) →
    ∃ r : ℝ, 0<r ∧ ∀ ε : ℝ, |ε| ≤ r → ∀ y : Mark, LinearIndependent ℝ (Γ ε y) := by
  intro τ φ Γ seed
  let L := A.operator sw
  have hL : ContMDiff I 𝓘(ℝ,(Fin q → ℝ) →L[ℝ] (Fin q → ℝ)) ∞ L :=
    contMDiff_finsetSum fun s _ => (hsw s).smul contMDiff_const
  obtain ⟨r,hr,Ω,hΩ,hsl,_,_,hΦ,_⟩ := manifoldSmallCouplingOn L base univ univ isOpen_univ isCompact_univ
    (subset_refl _) hL.contMDiffOn hb.contMDiffOn
  obtain ⟨r',hr',hsol⟩ := A.exists_solved_material sw base hsw hb
  apply compact_mark_rank_interval (fun z : ℝ × Mark => LinearIndependent ℝ (Γ z.1 z.2)) n q seed
  intro y
  let c := foot y
  let e := extChartAt I c
  have hy : foot y ∈ e.source := mem_extChartAt_source (I := I) c
  let rd (f : ℝ × M → ℝ) (z : ℝ × Mark) (s : Fin n) :=
    fderiv ℝ (fun v => f (z.1,e.symm v)) (e (foot z.2)) (b s)
  let F (i : Fin q) (z : ℝ × M) := solvedScalarFamily A sw base z.1 z.2 i
  let G (a : Fin 2) (g : Fin k) (j : Fin 2) (z : ℝ × M) := pub a g j z.2
  let B (z : ℝ × Mark) := masterReadMatrix recv (diag z.2) (fun i => amp i (foot z.2)) δ C code
    (fun a g => primaryHessian (τ z.2 a g) (φ z.2 a g))
    (fun i => rd (F i) z) (fun a g j => rd (G a g j) z)
  have hΩ₀ : (0,foot y) ∈ Ω := hsl ⟨⟨neg_nonpos.mpr hr.le,hr.le⟩,mem_univ _⟩
  have hF i s : ContinuousAt (fun z => rd (F i) z s) (0,y) :=
    continuous_chart_partial b c foot hfoot y hy (F i) Ω hΩ hΩ₀
      ((ContinuousLinearMap.proj i : (Fin q → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn hΦ) s
  have hG a g j s : ContinuousAt (fun z => rd (G a g j) z s) (0,y) :=
    continuous_chart_partial b c foot hfoot y hy (G a g j) univ isOpen_univ (mem_univ _)
      ((hpub a g j).comp contMDiff_snd).contMDiffOn s
  have hB : ContinuousAt B ((0 : ℝ),y) :=
    masterReadMatrix_continuousAt ((0 : ℝ),y) recv (fun z => diag z.2)
      (fun z i => amp i (foot z.2)) δ C code
      (fun z a g => primaryHessian (τ z.2 a g) (φ z.2 a g))
      (fun z i => rd (F i) z) (fun z a g j => rd (G a g j) z)
      (fun i => ((hd i).comp continuous_snd).continuousAt)
      (fun i => ((hamp i).comp (hfoot.comp continuous_snd)).continuousAt)
      (fun a g p l => ((primaryHessian_circle_continuous _ _ (ha a g 0) (ha a g 1) p l).comp
        continuous_snd).continuousAt) hF hG
  have rank (z : ℝ × Mark) (hc : foot z.2 ∈ e.source) (he : z.1 ∈ Icc (-r') r') :
      LinearIndependent ℝ (Γ z.1 z.2) ↔ q ≤ (B z).rank := by
    let β := materialChartBasis b hc
    have hpot i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => F i (z.1,x)) :=
      (ContinuousLinearMap.proj i : (Fin q → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp (hsol _ he).1
    have oldRead (i s) : rd (F i) z s =
        intrinsicScalarFirst (I := I) (fun x => F i (z.1,x)) (foot z.2) (β s) :=
      (materialChartBasis_first b hc _ (hpot i) s).symm
    have pubRead a g j s : rd (G a g j) z s = intrinsicScalarFirst (I := I) (pub a g j) (foot z.2) (β s) :=
      (materialChartBasis_first b hc _ (hpub a g j) s).symm
    exact masterReadMatrix_independent (foot z.2) β (fun i x => F i (z.1,x)) pub recv (diag z.2)
      (fun i => amp i (foot z.2)) δ C code (τ z.2) (φ z.2) (fun i => rd (F i) z)
      (fun a g j => rd (G a g j) z) oldRead pubRead
  have chart := ((hfoot.comp continuous_snd).continuousAt (x := ((0 : ℝ),y))).preimage_mem_nhds
    ((isOpen_extChartAt_source c).mem_nhds hy)
  have slab := (continuous_fst : Continuous (@Prod.fst ℝ Mark)).continuousAt (x := (0,y))
  have he : ∀ᶠ z : ℝ × Mark in 𝓝 (0,y), z.1 ∈ Ioo (-r') r' :=
    slab.preimage_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hr') hr')
  refine ⟨B,hB,?_⟩
  filter_upwards [chart,he] with z h₁ h₂
  exact rank z h₁ ⟨h₂.1.le,h₂.2.le⟩

section Strengthen

variable {V : ℝ × Mark → Type*} [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace (StressCoordinateModel n) V)] [FiberBundle (StressCoordinateModel n) V]
  [VectorBundle ℝ (StressCoordinateModel n) V] [IsContinuousRiemannianBundle (StressCoordinateModel n) V]

/-- Intersect a newly proved two-sided rank interval with the positive
payment window without changing the tensors, buffers or lower bound. -/
theorem paid_window_add_rank (paid rank : ℝ → Prop) (A : MeasuringLayout Site Color (Fin q)) (sw : Site → M → ℝ)
    (base : M → Fin q → ℝ) (B : (z : ℝ × Mark) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : ℝ × Mark) → RetainedOldLineName n → V z →L[ℝ] ℝ) (mask : ℝ × Mark → OldLine n → ℝ)
    (window : PaidPhysicalWindow (I := I) paid A sw base B row mask)
    (keep : ∃ r : ℝ, 0<r ∧ ∀ ε, |ε| ≤ r → rank ε) :
    PaidPhysicalWindow (I := I) (fun ε => paid ε ∧ rank ε) A sw base B row mask := by
  obtain ⟨t,K,a,κ,ha,hκ,hK,hsrc,hcover,hjet,hsolve,hpaid⟩ := window
  obtain ⟨r,hr,hnew⟩ := keep
  refine ⟨t,K,min a r,κ,lt_min ha hr,hκ,hK,hsrc,hcover,?_,?_,?_⟩
  · intro d
    obtain ⟨C,hC,h⟩ := hjet d
    exact ⟨C,hC,fun ε hε => h ε (hε.trans (min_le_left _ _))⟩
  · exact fun ε hε => hsolve ε (hε.trans (min_le_left _ _))
  · intro ε hε
    exact ⟨hpaid ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩,hnew ε (by
      rw [abs_of_pos hε.1]; exact hε.2.trans (min_le_right _ _))⟩

/-- Two conclusions over one original measuring family and one stress
map have a common interval and the same prescribed-metric floor. -/
theorem paid_window_both (paid rank signature : ℝ → Prop) (A : MeasuringLayout Site Color (Fin q)) (sw : Site → M → ℝ)
    (base : M → Fin q → ℝ) (B : (z : ℝ × Mark) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : ℝ × Mark) → RetainedOldLineName n → V z →L[ℝ] ℝ) (mask : ℝ × Mark → OldLine n → ℝ)
    (hw : PaidPhysicalWindow (I := I) (fun ε => paid ε ∧ rank ε) A sw base B row mask)
    (hs : PaidPhysicalWindow (I := I) (fun ε => paid ε ∧ signature ε) A sw base B row mask) :
    PaidPhysicalWindow (I := I) (fun ε => paid ε ∧ rank ε ∧ signature ε) A sw base B row mask := by
  obtain ⟨t,K,a,κ,ha,hκ,hK,hsrc,hcover,hjet,hsolve,hpaid⟩ := hw
  obtain ⟨_,_,r,_,hr,_,_,_,_,_,_,hboth⟩ := hs
  refine ⟨t,K,min a r,κ,lt_min ha hr,hκ,hK,hsrc,hcover,?_,?_,?_⟩
  · intro k
    obtain ⟨C,hC,h⟩ := hjet k
    exact ⟨C,hC,fun ε hε => h ε (hε.trans (min_le_left _ _))⟩
  · exact fun ε hε => hsolve ε (hε.trans (min_le_left _ _))
  · intro ε hε
    have h₁ := hpaid ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
    exact ⟨h₁.1,h₁.2,(hboth ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩).2⟩

/-- Choose a strictly positive coupling below a prescribed upper bound.
The improved payment predicate is read at that same coupling as the
smooth inverse equation and the original quantitative stress estimate. -/
theorem paid_window_choose (paid : ℝ → Prop) (A : MeasuringLayout Site Color (Fin q)) (sw : Site → M → ℝ)
    (base : M → Fin q → ℝ) (B : (z : ℝ × Mark) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : ℝ × Mark) → RetainedOldLineName n → V z →L[ℝ] ℝ) (mask : ℝ × Mark → OldLine n → ℝ)
    (hw : PaidPhysicalWindow (I := I) paid A sw base B row mask) (upper : ℝ) (hu : 0<upper) :
    ∃ ε ∈ Ioo 0 upper, paid ε ∧ ContMDiff I 𝓘(ℝ,Fin q → ℝ) ∞ (solvedScalarFamily A sw base ε) ∧
      (∀ x, couplingOperator (A.operator sw) (ε,x) (solvedScalarFamily A sw base ε x) = base x) ∧
      ∃ κ : ℝ, 0<κ ∧ ∀ mark : Mark, ∀ s : Finset (OldLine n), s.card = (31*n+9)/10 →
        ∀ Q : V (ε,mark), B (ε,mark) Q = 0 → κ*‖Q‖^2 ≤ ∑ i ∈ s, (mask (ε,mark) i*row (ε,mark) i Q)^2 := by
  obtain ⟨_,_,a,κ,ha,hκ,_,_,_,_,works,pay⟩ := hw
  let ε := min a upper / 2
  have he : 0<ε := half_pos (lt_min ha hu)
  have hlt := half_lt_self (lt_min ha hu)
  have hea : ε≤a := hlt.le.trans (min_le_left _ _)
  obtain ⟨smooth,solve,good⟩ := works ε (by rw [abs_of_pos he]; exact hea)
  exact ⟨ε,⟨he,hlt.trans_le (min_le_right _ _)⟩,pay ε ⟨he,hea⟩,smooth,solve,κ,hκ,fun mark => (good mark).1⟩

end Strengthen

section Native

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  {pos : 0<n} (D : NativeInventory I M n pos)

private local instance coupledMasterRankCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

def nativeCoupledGammaRows {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((D.beforePulse+1)*colors n) → ℝ) {lo hi : ℝ} (ε : ℝ) (mark : PaidMark n M lo hi) :=
  let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let axis := fundedTorusAxis n
  let recv := fundedReceiver D.name
  let amp := siteAmplitude upperSiteLabel d
  let base := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
  let angles (j : Fin 2) (a : Fin 2) (g : Fin (count n)) := (publicAngle axis z.elementary a g j mark.2.1).toReal
  intrinsicMasterRows (I := I) (fun i y => solvedScalarFamily A ds base ε y i) (publicScalar axis z raw) recv
    (pulseDiagonal (Fin.last D.beforePulse) mark.2.2.val) (fun i => amp i mark.1) δ C
    (restoredMasterCode z D.name recv (rowCode code)) (angles 0) (angles 1) mark.1

theorem nativeCoupledGammaRows_zero {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((D.beforePulse+1)*colors n) → ℝ) {lo hi : ℝ} (mark : PaidMark n M lo hi) :
    nativeCoupledGammaRows D raw z m ρ θ d ds δ C code 0 mark = nativeGammaRows D raw z m ρ θ d δ C code mark := by
  simp only [nativeCoupledGammaRows,solvedScalarFamily_zero,nativeGammaRows]

/-- The previous native C05 paid window, with the exact same held-map
tensor rank and all G05 returns required *at the same positive coupling*. -/
def NativeRankPaidWindow {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ) : Prop :=
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric metric b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := I) b foot continuous_fst
  let axis := fundedTorusAxis n
  let recv := fundedReceiver D.name
  let detector := restoredMasterCode z D.name recv (rowCode code)
  let G := characterPhysicalFields (Iso := Fin D.ordinaryCount) (z.integerRead axis) (fun j => raw (.inl j))
  let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
  let ren := D.name.trans expandName
  let tag (s : RetainedSite n (D.beforePulse+1)) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
  let angles (a l i) (mark : PaidMark n M lo hi) := publicAngle axis z.elementary a l i mark.2.1
  let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
  PaidPhysicalWindow (I := I)
    (fun ε => CoupledQuint.Returns (I := I) pos D.name (layout m) G θ upperSiteLabel (paidSiteColor (n := n)) d ε
      (solvedScalarFamily A ds base ε) ∧ ∀ mark : PaidMark n M lo hi,
        LinearIndependent ℝ (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark))
    A ds base (coupledPhysicalHeld (n := n) foot σ A ds d base recv (paidPulse (Fin.last D.beforePulse)) δ C detector harm)
    (physicalOptionalReading (n := n) foot σ (fun l => G (.inl (.inl l))))
    (fun v j => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) j (foot v.2))

theorem NativeFourierCandidate.rank_paid (Cdrop : ℕ) {Nmin : Fin 2 → ℕ} (f₀ : D.Inputs → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (hds : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ds s)) (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s))
    (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (cand : NativeFourierCandidate D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code z m) :
    let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
    (∀ mark : PaidMark n M lo hi, LinearIndependent ℝ (nativeGammaRows D raw z m ρ θ d δ C code mark)) →
      NativeRankPaidWindow D raw z m ρ sf θ d ds b g lo hi δ C code := by
  intro raw seed
  let axis := fundedTorusAxis n
  let name := D.name
  let recv := fundedReceiver name
  let detector := restoredMasterCode z name recv (rowCode code)
  let pulse := Fin.last D.beforePulse
  let X := PaidMark n M lo hi
  let foot : X → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  let diag := fun y : X => pulseDiagonal pulse y.2.2.val
  let A := CoupledQuint.measuring pos name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base (x : M) (i : Fin (D.beforePulse+1)) := restoredScalarList pos axis z m name ρ θ raw i x
  let G := characterPhysicalFields (Iso := Fin D.ordinaryCount) (z.integerRead axis) (fun j => raw (.inl j))
  let sup (j : Edge (oldIncidence pos)) (x : M) := oldBatchScale (n := n) z.oldScale₁ z.oldScale₂ j.val.1 * raw (.inr (.inl j)) x
  let bank (a : Fin 2) (j : PaidName (Quints n) (Triples n)) (x : M) := (z.masterScale a : ℝ) * raw (.inr (.inr (a,j))) x
  let angles (a l i) (y : X) := publicAngle axis z.elementary a l i y.2.1
  have hraw i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff D.atlas (D.jetCoordinates t) i)
  have hG i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) := linearMaterialPotential_smooth _ _ (fun _ => hraw _)
  have hb : ContMDiff I 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ base :=
    CoupledQuint.baseFields_smooth pos name (layout m) z.actualShift G ρ sup θ bank hG hρ
      (fun _ => contMDiff_const.mul (hraw _)) hθ (fun _ _ => contMDiff_const.mul (hraw _))
  have hdiag (i : Fin (D.beforePulse+1)) : Continuous (fun y => diag y i) := by
    by_cases hp : i = pulse <;> simp only [diag,pulseDiagonal,hp,if_true,if_false] <;> fun_prop
  have ha (a l i) : Continuous (angles a l i) :=
    (continuous_publicAngle axis z.elementary a l i).comp (continuous_fst.comp continuous_snd)
  let σ := NativeStress.reading (I := I) b foot continuous_fst
  let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
  let B := coupledPhysicalHeld (I := I) (n := n) (V := (NativeStress.core (I := I) b foot continuous_fst).Fiber)
    foot σ A ds d base recv (paidPulse pulse) δ C detector harm
  let returns (ε : ℝ) := CoupledQuint.Returns (I := I) pos name (layout m) G θ upperSiteLabel
    (paidSiteColor (n := n)) d ε (solvedScalarFamily A ds base ε)
  let rank (ε : ℝ) := ∀ y : X, LinearIndependent ℝ (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε y)
  have first : rank 0 := by
    intro y
    rw [nativeCoupledGammaRows_zero]
    exact seed y
  have window : ∃ c : ℝ, 0<c ∧ ∀ ε, |ε|≤c → rank ε :=
    coupled_master_rank_interval A ds hds base hb b foot continuous_fst (publicScalar axis z raw)
      (fun a l i => hG _) recv diag hdiag (siteAmplitude upperSiteLabel d)
      (fun i => (siteAmplitude_contMDiff upperSiteLabel d hd i).continuous) δ C detector angles ha first
  have own := cand.2.2.2.2.1 δ
  unfold NativePaidWindow at own
  unfold NativeRankPaidWindow
  exact paid_window_add_rank (I := I) (V := (NativeStress.core (I := I) b foot continuous_fst).Fiber)
    returns rank A ds base B _ _ own window

/-- The exact positive-coupling predicate, with the physical four
moment returns, solved material tensor independence and both signature
bounds on the same stress kernel. -/
def NativeCoupledKernelWindow {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ) : Prop :=
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric metric b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := I) b foot continuous_fst
  let axis := fundedTorusAxis n
  let recv := fundedReceiver D.name
  let detector := restoredMasterCode z D.name recv (rowCode code)
  let G := characterPhysicalFields (Iso := Fin D.ordinaryCount) (z.integerRead axis) (fun j => raw (.inl j))
  let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
  let ren := D.name.trans expandName
  let tag (s : RetainedSite n (D.beforePulse+1)) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
  let angles (a l i) (mark : PaidMark n M lo hi) := publicAngle axis z.elementary a l i mark.2.1
  let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
  let B := coupledPhysicalHeld (n := n) foot σ A ds d base recv (paidPulse (Fin.last D.beforePulse)) δ C detector harm
  PaidPhysicalWindow (I := I)
    (fun ε => CoupledQuint.Returns (I := I) pos D.name (layout m) G θ upperSiteLabel (paidSiteColor (n := n)) d ε
      (solvedScalarFamily A ds base ε) ∧ (∀ mark : PaidMark n M lo hi,
        LinearIndependent ℝ (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark)) ∧
      HeldStressInertia foot σ B (n/8) ε)
    A ds base B
    (physicalOptionalReading (n := n) foot σ (fun l => G (.inl (.inl l))))
    (fun v j => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) j (foot v.2))

private theorem combine_rank_inertia_window {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (rankPaid : NativeRankPaidWindow D raw z m ρ sf θ d ds b metric lo hi δ C code)
    (inertia : NativePaidInertiaWindow (fundedTorusAxis n) z m raw D.name ρ sf θ d ds b metric
      (Fin.last D.beforePulse) lo hi δ C (restoredMasterCode z D.name (fundedReceiver D.name) (rowCode code))) :
    NativeCoupledKernelWindow D raw z m ρ sf θ d ds b metric lo hi δ C code := by
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric metric b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := I) b foot continuous_fst
  let axis := fundedTorusAxis n
  let recv := fundedReceiver D.name
  let detector := restoredMasterCode z D.name recv (rowCode code)
  let G := characterPhysicalFields (Iso := Fin D.ordinaryCount) (z.integerRead axis) (fun j => raw (.inl j))
  let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base (x : M) (i : Fin (D.beforePulse+1)) := restoredScalarList pos axis z m D.name ρ θ raw i x
  let angles (a l i) (y : PaidMark n M lo hi) := publicAngle axis z.elementary a l i y.2.1
  let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
  let B := coupledPhysicalHeld (I := I) (n := n) (V := (NativeStress.core (I := I) b foot continuous_fst).Fiber)
    foot σ A ds d base recv (paidPulse (Fin.last D.beforePulse)) δ C detector harm
  let returns (ε : ℝ) := CoupledQuint.Returns (I := I) pos D.name (layout m) G θ upperSiteLabel
    (paidSiteColor (n := n)) d ε (solvedScalarFamily A ds base ε)
  let rank (ε : ℝ) := ∀ mark : PaidMark n M lo hi,
    LinearIndependent ℝ (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark)
  unfold NativeRankPaidWindow at rankPaid
  unfold NativePaidInertiaWindow at inertia
  unfold NativeCoupledKernelWindow
  exact paid_window_both (I := I) (V := (NativeStress.core (I := I) b foot continuous_fst).Fiber)
    returns rank (fun ε => HeldStressInertia foot σ B (n/8) ε) A ds base B _ _ rankPaid inertia

/-- Fitted flags and cutoffs preceding a final open numerical
neighborhood, with simultaneous tensor rank, inertia, quantitative
floor and exact returns on the candidate's actual solved fields. -/
def NativeCoupledKernelFiber (Cdrop : ℕ) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) : Prop :=
  let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := I) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := I) (rewrittenList pos D.name raw ρ θ base) D.name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := I) pos D.name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms D.name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows I (rewrittenList pos D.name raw ρ θ base) (fundedReceiver D.name) (Fin.last D.beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code z m ∧
          NativeCoupledKernelWindow D raw z m ρ sf θ d ds b g lo hi δ C code

theorem NativeFullInertiaFiber.coupled (Cdrop : ℕ) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (lib : BankCutoffLibrary (I := I) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (full : NativeFullInertiaFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C) :
    NativeCoupledKernelFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C := by
  let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,choose⟩ := full
  unfold NativeCoupledKernelFiber
  intro raw' base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hm,cand,rank,hsig⟩ := choose δ hδ J hJ hbase
  refine ⟨z,m,hm,cand,?_⟩
  have rpaid := NativeFourierCandidate.rank_paid D Cdrop f₀ hf t b g ρ sf θ sw d ds prog.smooth
    (fun a => (lib.1 θ hθ a).1) sites.layout.selector_smooth sites.layout.donor_smooth lo hi δ C code z m cand rank
  exact combine_rank_inertia_window D raw z m ρ sf θ d ds b g lo hi δ C code rpaid hsig

theorem NativeInventory.elect_coupled_kernel (Cdrop : ℕ)
    (hn : max (nativeCoefficientThreshold Cdrop) (fundedInertiaThreshold 35) ≤ n)
    (hd : Module.finrank ℝ E = n) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (Nmin : Fin 2 → ℕ)
    (lo hi : ℝ) (hl : 0<lo)
    (W : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))) (hW : IsOpen W)
    (hw : W.Nonempty) :
    let b := (Module.finBasis ℝ E).reindex (finCongr hd)
    ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
      (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank ∧
    ∃ w ∈ W, ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ,
      ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0 < volume region →
        NativeCoupledKernelFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C := by
  intro b
  obtain ⟨C,hC,h13,old,ho,bank,hb,lib,w,hw',t,full⟩ :=
    D.elect_full_rank_inertia Cdrop hn hd g f₀ hf Nmin lo hi hl W hW hw
  exact ⟨C,hC,h13,old,ho,bank,hb,lib,w,hw',t,fun region hreg =>
    NativeFullInertiaFiber.coupled D Cdrop Nmin f₀ hf t b g old bank lib w region lo hi C (full region hreg)⟩

end Native

#print axioms coupled_master_rank_interval
#print axioms NativeFourierCandidate.rank_paid
#print axioms NativeInventory.elect_coupled_kernel
#print axioms paid_window_choose

end CriticalEmbedding.Coefficients.FlagStarRows
