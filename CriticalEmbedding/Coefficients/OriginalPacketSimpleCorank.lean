import CriticalEmbedding.Coefficients.OriginalPacketCorankWindow
import CriticalEmbedding.Coefficients.CompactProjectiveRoots

/-! # Elimination of the left line at a simple matrix rank loss

On a pivot of codimension one in the target, the remaining coordinate of
a nonzero left null vector cannot vanish. Normalizing it to one eliminates
all the other left coefficients. The residual equations and their mark
derivatives below use the actual remaining columns of the same matrix.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.NativeStress

open Function Set Module Bundle Manifold Matrix Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

namespace SimpleLeft

variable {r k : ℕ}
local notation "Blocks" => RectangularData r 1 k
local notation "Left" => RectBlock 1 r
local notation "Tail" => RectBlock 1 k
local notation "OpenPivot" => rectangularPivotOpen r 1 k

/-- The pivot and free column equations for a left row whose last
coefficient is one. -/
def equations (t : Blocks × Left) : Left × Tail :=
  ((Matrix.of t.2)*(Matrix.of t.1.1.1)+Matrix.of t.1.1.2.2,
    (Matrix.of t.2)*(Matrix.of t.1.1.2.1)+Matrix.of t.1.2)

/-- The unique left pivot row obtained from the pivot columns. -/
def pivotLeft (Z : Blocks) : Left :=
  -(Matrix.of Z.1.2.2)*(Matrix.of Z.1.1)⁻¹

theorem equations_contDiff : ContDiff ℝ ∞ (equations (r := r) (k := k)) := by
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    change ContDiff ℝ ∞ (fun z : Blocks×Left => (∑ u,z.2 i u*z.1.1.1 u j)+z.1.1.2.2 i j)
    exact (ContDiff.sum (fun u _ => by fun_prop)).add (by fun_prop)
  · apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    change ContDiff ℝ ∞ (fun z : Blocks×Left => (∑ u,z.2 i u*z.1.1.2.1 u j)+z.1.2 i j)
    exact (ContDiff.sum (fun u _ => by fun_prop)).add (by fun_prop)

theorem pivotLeft_contDiffOn : ContDiffOn ℝ ∞ (pivotLeft (r := r) (k := k)) OpenPivot := by
  let aux (Z : Blocks) : RectangularData r 1 r :=
    ((Z.1.1,(1 : Matrix (Fin r) (Fin r) ℝ),Z.1.2.2),0)
  have sm : ContDiff ℝ ∞ aux := by dsimp [aux]; fun_prop
  have eq (Z : Blocks) : rectangularNormal (aux Z)=pivotLeft Z := by
    change (0 : Matrix (Fin 1) (Fin r) ℝ)-Matrix.of Z.1.2.2*((Matrix.of Z.1.1)⁻¹*1)=
      -(Matrix.of Z.1.2.2)*(Matrix.of Z.1.1)⁻¹
    rw [Matrix.mul_one,zero_sub,Matrix.neg_mul]
  exact ((contDiffOn_rectangularNormal r 1 r).comp sm.contDiffOn (fun _ hz => hz)).congr (fun Z _ => (eq Z).symm)

theorem on_pivot_graph (Z : Blocks) (hp : Z∈OpenPivot) :
    equations (Z,pivotLeft Z)=(0,rectangularNormal Z) := by
  let A := Matrix.of Z.1.1
  let B := Matrix.of Z.1.2.1
  let C := Matrix.of Z.1.2.2
  let «D» := Matrix.of Z.2
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hp
  apply Prod.ext
  · change (-C*A⁻¹)*A+C=0
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one,neg_add_cancel]
  · change (-C*A⁻¹)*B+«D»=«D»-C*(A⁻¹*B)
    rw [Matrix.mul_assoc,Matrix.neg_mul]
    abel

theorem left_of_pivot_columns (Z : Blocks) (hp : Z∈OpenPivot) (L : Left) (s : ℝ)
    (hz : Matrix.of L*Matrix.of Z.1.1+s•(Matrix.of Z.1.2.2)=0) :
    L=s•pivotLeft Z := by
  let A := Matrix.of Z.1.1
  let C := Matrix.of Z.1.2.2
  have hit : Matrix.of L*A=-(s•C) := eq_neg_of_add_eq_zero_left hz
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hp
  change Matrix.of L=s•(-C*A⁻¹)
  calc
    _ = (Matrix.of L*A)*A⁻¹ := by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv A hu,Matrix.mul_one]
    _ = s•(-C*A⁻¹) := by rw [hit,← smul_neg,Matrix.smul_mul]

/-- On the normalized left-line chart the entire zero incidence is
the graph of the pivot left row over the original Schur zero set. -/
theorem zero_iff (Z : Blocks) (hz : Z∈OpenPivot) (L : Left) :
    equations (Z,L)=0 ↔ L=pivotLeft Z ∧ rectangularNormal Z=0 := by
  constructor
  · intro h
    have first : Matrix.of L*Matrix.of Z.1.1+(1:ℝ)•(Matrix.of Z.1.2.2)=0 := by
      rw [one_smul]
      exact congrArg Prod.fst h
    have he := left_of_pivot_columns Z hz L 1 first
    rw [one_smul] at he
    refine ⟨he,?_⟩
    rw [he,on_pivot_graph Z hz] at h
    exact congrArg Prod.snd h
  · rintro ⟨rfl,h⟩
    rw [on_pivot_graph Z hz,h] <;> rfl

/-- Vertical variations of the normalized projective coefficients at
fixed matrix. The first block is injective on the pivot domain. -/
def leftVariation (Z : Blocks) : Left →ₗ[ℝ] Left × Tail where
  toFun L := (Matrix.of L*Matrix.of Z.1.1,Matrix.of L*Matrix.of Z.1.2.1)
  map_add' L M := Prod.ext (Matrix.add_mul _ _ _) (Matrix.add_mul _ _ _)
  map_smul' s L := Prod.ext (Matrix.smul_mul _ _ _) (Matrix.smul_mul _ _ _)

theorem leftVariation_fst_injective (Z : Blocks) (hp : Z∈OpenPivot) :
    Injective (fun L => (leftVariation Z L).1) := by
  intro u v h
  let A := Matrix.of Z.1.1
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hp
  change Matrix.of u*A=Matrix.of v*A at h
  have mult := congrArg (fun T : Matrix (Fin 1) (Fin r) ℝ => T*A⁻¹) h
  simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv A hu,Matrix.mul_one] using mult

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (data : X → Blocks) (U : Set X) (hU : IsOpen U)
  (smooth : ContDiffOn ℝ ∞ data U) (pivot : ∀ t∈U,data t∈OpenPivot)

def markedEquation (t : X×Left) : Left × Tail := equations (data t.1,t.2)

def graphMark (t : X) : X × Left := (t,pivotLeft (data t))

/-- In these coordinates, the derivative of the residual equations with
the left line moving on its pivot graph has zero pivot component and
the genuine Schur derivative on all the remaining columns. -/
theorem markedEquation_graph_deriv (x : X) (hx : x∈U) (u : X) :
    let g := fun t => pivotLeft (data t)
    let F := markedEquation data
    fderiv ℝ F (x,g x) (u,fderiv ℝ g x u) =
      (0,fderiv ℝ (rectangularNormal ∘ data) x u) := by
  intro g F
  let S := rectangularNormal (r := r) (m := 1) (n := k) ∘ data
  have dg := ((pivotLeft_contDiffOn.comp smooth pivot).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have ds := (((contDiffOn_rectangularNormal r 1 k).comp smooth pivot).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have fd := ((smooth.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).comp (x,g x) differentiableAt_fst
  have dF := (equations_contDiff.differentiable (by simp) (data x,g x)).comp (x,g x) (fd.prodMk differentiableAt_snd)
  have lhs := dF.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk dg.hasFDerivAt)
  have rhs := (hasFDerivAt_const x (0 : Left)).prodMk ds.hasFDerivAt
  have agree : (fun t => F (t,g t)) =ᶠ[𝓝 x] (fun t => ((0 : Left),S t)) := by
    filter_upwards [hU.mem_nhds hx] with t ht
    exact on_pivot_graph (data t) (pivot t ht)
  have same := (lhs.congr_of_eventuallyEq agree.symm).unique rhs
  exact DFunLike.congr_fun same u

theorem markedEquation_vertical_deriv (x : X) (hx : x∈U) (L dL : Left) :
    fderiv ℝ (markedEquation data) (x,L) (0,dL)=leftVariation (data x) dL := by
  let F := markedEquation data
  have fd := ((smooth.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).comp (x,L) differentiableAt_fst
  have hd := (equations_contDiff.differentiable (by simp) (data x,L)).comp (x,L) (fd.prodMk differentiableAt_snd)
  let V := (leftVariation (data x)).toContinuousLinearMap
  have eq : (fun d => F (x,d))=(fun d => V d+(Matrix.of (data x).1.2.2,Matrix.of (data x).2)) := rfl
  have first := hd.hasFDerivAt.comp L (hasFDerivAt_prodMk_right (𝕜 := ℝ) x L)
  have second := V.hasFDerivAt.add_const (Matrix.of (data x).1.2.2,Matrix.of (data x).2)
  rw [eq] at first
  exact DFunLike.congr_fun (first.unique second) dL

/-- Simplicity of a root nominated by an angle and a normalized left
line is equivalent to injectivity in the angle of the reduced Schur row.
A kernel vector of the normalized mark derivative has its left velocity
uniquely prescribed by the derivative of the pivot line. -/
theorem markedEquation_simple_iff (x : X) (hx : x∈U) :
    let g := fun t => pivotLeft (data t)
    let J := fderiv ℝ (markedEquation data) (x,g x)
    let N := fderiv ℝ (rectangularNormal ∘ data) x
    (∀ u v, J (u,v)=0 ↔ N u=0 ∧ v=fderiv ℝ g x u) ∧ (Injective J ↔ Injective N) := by
  intro g J N
  have kernel (u : X) (v : Left) : J (u,v)=0 ↔ N u=0 ∧ v=fderiv ℝ g x u := by
    let d := fderiv ℝ g x u
    have split : J (u,v)=((0,N u):Left×Tail)+leftVariation (data x) (v-d) := by
      have uv : (u,v)=(u,d)+(0,v-d) := Prod.ext (add_zero u).symm (by change v=d+(v-d); abel)
      rw [uv,map_add,markedEquation_graph_deriv data U hU smooth pivot x hx u,
        markedEquation_vertical_deriv data U hU smooth x hx (g x) (v-d)]
    constructor
    · intro h
      rw [split] at h
      have killed : (leftVariation (data x) (v-d)).1=0 := by simpa using congrArg Prod.fst h
      have z : v-d=0 := leftVariation_fst_injective (data x) (pivot x hx)
        (killed.trans (congrArg Prod.fst (map_zero (leftVariation (data x)))).symm)
      rw [z,map_zero,add_zero] at h
      exact ⟨congrArg Prod.snd h,sub_eq_zero.mp z⟩
    · rintro ⟨h₀,h₁⟩
      rw [split,h₀,show v-d=0 from sub_eq_zero.mpr h₁,map_zero] <;> rfl
  refine ⟨kernel,?_⟩
  constructor
  · intro inject
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm ?_ bot_le
    intro u hu
    have hz := (kernel u (fderiv ℝ g x u)).2 ⟨hu,rfl⟩
    have eq := inject (hz.trans (map_zero J).symm)
    exact congrArg Prod.fst eq
  · intro inject
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm ?_ bot_le
    rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := (kernel u v).1 h
    have zu := inject (hu.trans (map_zero N).symm)
    exact Prod.ext zu (by rw [hv,zu,map_zero] <;> rfl)

end SimpleLeft

section OutputRows

variable {r k h w : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (target : Basis (Fin h) ℝ W) (source : Basis (Fin w) ℝ V)
  (rows : (Fin r⊕Fin 1) ≃ Fin h) (cols : (Fin r⊕Fin k) ≃ Fin w)

def simplePacketBlocks (A : Matrix (Fin h) (Fin w) ℝ) : RectangularData r 1 k :=
  regroupRectangular r 1 k (fun i j => A (rows i) (cols j))

/-- Every actual corank-one matrix has a chart with exactly one remaining
row, with no choice of an ambient distinguished normal direction. -/
theorem exists_simplePacketBlocks (A : Matrix (Fin h) (Fin w) ℝ) (corank : A.rank+1=h) :
    ∃ (e : (Fin A.rank⊕Fin 1) ≃ Fin h) (f : (Fin A.rank⊕Fin (w-A.rank)) ≃ Fin w),
      simplePacketBlocks e f A∈rectangularPivotOpen A.rank 1 (w-A.rank) := by
  obtain ⟨i,j,minor⟩ := existsInvertibleRectangularPivot A
  obtain ⟨e,ei⟩ := completeFirstPivot i
  obtain ⟨f,fj⟩ := completeFirstPivot j
  have rem : 1=h-A.rank := by omega
  let e' := (Equiv.sumCongr (Equiv.refl _) (finCongr rem)).trans e
  refine ⟨e',f,?_⟩
  have hit : Matrix.of (simplePacketBlocks e' f A).1.1=A.submatrix i j := by
    ext a b
    change A (e (.inl a)) (f (.inl b))=A (i a) (j b)
    rw [ei,fj]
  change (Matrix.of (simplePacketBlocks e' f A).1.1).det ≠ 0
  rwa [hit]

/-- Original weak-output covector with specified pivot coefficients and
specified coefficient on the omitted basis vector. -/
def packetLeftCovector (L : RectBlock 1 r) (s : ℝ) : Module.Dual ℝ W :=
  (∑ i, L 0 i • target.coord (rows (.inl i))) + s • target.coord (rows (.inr 0))

theorem packetLeftCovector_pivot (L : RectBlock 1 r) (s : ℝ) (i : Fin r) :
    packetLeftCovector target rows L s (target (rows (.inl i)))=L 0 i := by
  simp [packetLeftCovector,LinearMap.sum_apply,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]

theorem packetLeftCovector_last (L : RectBlock 1 r) (s : ℝ) :
    packetLeftCovector target rows L s (target (rows (.inr 0)))=s := by
  simp [packetLeftCovector,LinearMap.sum_apply,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]

theorem packetLeftCovector_recover (l : Module.Dual ℝ W) :
    packetLeftCovector target rows (fun _ i => l (target (rows (.inl i)))) (l (target (rows (.inr 0))))=l := by
  apply target.ext
  intro j
  obtain ⟨u,rfl⟩ := rows.surjective j
  rcases u with i | i
  · exact packetLeftCovector_pivot target rows _ _ i
  · have last : i=0 := Subsingleton.elim _ _
    subst i
    exact packetLeftCovector_last target rows _ _

/-- The two blocks of the normalized equation are the values of this
physical covector on all columns of the physical weak map. -/
theorem packetLeftCovector_columns (T : V →ₗ[ℝ] W) (L : RectBlock 1 r) :
    let A := LinearMap.toMatrix source target T
    let Z := simplePacketBlocks rows cols A
    let l := packetLeftCovector target rows L 1
    (∀ i, l (T (source (cols (.inl i))))=(SimpleLeft.equations (Z,L)).1 0 i) ∧
      (∀ i, l (T (source (cols (.inr i))))=(SimpleLeft.equations (Z,L)).2 0 i) := by
  intro A Z l
  constructor <;> intro i <;>
    simp only [l,packetLeftCovector,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,one_smul,smul_eq_mul,
      SimpleLeft.equations,Matrix.add_apply,Matrix.mul_apply] <;> rfl

theorem packetLeftCovector_zero_iff (T : V →ₗ[ℝ] W) (L : RectBlock 1 r) :
    let A := LinearMap.toMatrix source target T
    let Z := simplePacketBlocks rows cols A
    (packetLeftCovector target rows L 1).comp T=0 ↔ SimpleLeft.equations (Z,L)=0 := by
  intro A Z
  obtain ⟨first,second⟩ := packetLeftCovector_columns target source rows cols T L
  constructor
  · intro killed
    have val (y : V) : packetLeftCovector target rows L 1 (T y)=0 := LinearMap.congr_fun killed y
    apply Prod.ext
    · funext i j
      have : i=0 := Subsingleton.elim _ _
      subst i
      exact (first j).symm.trans (val _)
    · funext i j
      have : i=0 := Subsingleton.elim _ _
      subst i
      exact (second j).symm.trans (val _)
  · intro zero
    apply source.ext
    intro j
    obtain ⟨i,rfl⟩ := cols.surjective j
    rcases i with i | i
    · exact (first i).trans (congrFun (congrFun (congrArg Prod.fst zero) 0) i)
    · exact (second i).trans (congrFun (congrFun (congrArg Prod.snd zero) 0) i)

/-- The physical null covectors form exactly the single line generated
by the normalized pivot covector when the actual Schur row vanishes.
If it is nonzero, there is no nonzero annihilating covector. -/
theorem packetLeftCovector_annihilators (T : V →ₗ[ℝ] W)
    (hp : simplePacketBlocks rows cols (LinearMap.toMatrix source target T)∈rectangularPivotOpen r 1 k) :
    let A := LinearMap.toMatrix source target T
    let Z := simplePacketBlocks rows cols A
    let signed := packetLeftCovector target rows (SimpleLeft.pivotLeft Z) 1
    signed (target (rows (.inr 0)))=1 ∧
      (signed.comp T=0 ↔ rectangularNormal Z=0) ∧
      ∀ l : Module.Dual ℝ W,l.comp T=0 →
        l=(l (target (rows (.inr 0))))•signed := by
  intro A Z signed
  have witness : signed.comp T=0 ↔ rectangularNormal Z=0 := by
    rw [packetLeftCovector_zero_iff target source rows cols T,SimpleLeft.zero_iff Z hp]
    exact and_iff_right rfl
  refine ⟨packetLeftCovector_last target rows _ _,witness,?_⟩
  intro l hl
  let L : RectBlock 1 r := fun _ i => l (target (rows (.inl i)))
  let s := l (target (rows (.inr 0)))
  have recover : packetLeftCovector target rows L s=l := packetLeftCovector_recover target rows l
  have first : Matrix.of L*Matrix.of Z.1.1+s•(Matrix.of Z.1.2.2)=0 := by
    ext i j
    have ii : i=0 := Subsingleton.elim _ _
    subst i
    have zero : packetLeftCovector target rows L s (T (source (cols (.inl j))))=0 := by
      rw [recover]
      exact LinearMap.congr_fun hl _
    simpa only [packetLeftCovector,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      Matrix.add_apply,Matrix.mul_apply,Matrix.smul_apply] using zero
  have pivot := SimpleLeft.left_of_pivot_columns Z hp L s first
  apply target.ext
  intro j
  obtain ⟨i,rfl⟩ := rows.surjective j
  rcases i with i | i
  · change L 0 i=s*signed (target (rows (.inl i)))
    rw [pivot,show signed (target (rows (.inl i)))=SimpleLeft.pivotLeft Z 0 i from
      packetLeftCovector_pivot target rows _ _ i]
    rfl
  · have ii : i=0 := Subsingleton.elim _ _
    subst i
    change s=s*signed (target (rows (.inr 0)))
    rw [packetLeftCovector_last,mul_one]

end OutputRows

section Physical

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f
local notation "Par" => NormalCoefficientParameters n
local notation "Host" => HeldChartMark Model (n/20)
local notation "FC" => Fin (2*n-1) → ℝ
local notation "Ang" => Fin (n/20) → ℝ
local notation "Ref" => ReferenceAmbient n

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance originalPacketSimpleCorankCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (lo hi : ℝ) (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (b : Basis (Fin n) ℝ (CriticalEmbedding.E n)) {p : ℕ} (coord : (Fin p → ℝ) ≃L[ℝ] Par)

local notation "Bop" => originalSlowCompression seed «D» raw z m ρ sf θ d ds lo hi ε δ C code
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "liftMark" x:max v:max pulse:max => ((x,(fun j : Fin (n/20) => ((v j : ℝ) : Real.Angle)),pulse) : PaidMark n M lo hi)
local notation "Frames" => Fin (2*n-1) → Host → StressCoordinateModel n

/-- The left covector and its Riesz representative have exactly the same
annihilation equation on the native paid kernel. -/
theorem packetLeftRiesz {V Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (T : V →ₗ[ℝ] Y) (l : Module.Dual ℝ Y) :
    let L := (InnerProductSpace.toDual ℝ Y).symm l.toContinuousLinearMap
    (∀ u, inner ℝ L (T u)=0) ↔ l.comp T=0 := by
  intro L
  have read (u : V) : inner ℝ L (T u)=l (T u) := InnerProductSpace.toDual_symm_apply
  simp only [read,LinearMap.ext_iff,LinearMap.comp_apply,LinearMap.zero_apply]

def angularPacketMatrix (x : M) (pulse : Icc lo hi) (a : Fin p → ℝ) (fr : Frames)
    (basis : Basis (Fin (n-1)) ℝ (Nrm x)) (v : Ang) : RectBlock (n-1) (2*n-1) :=
  projectedPacketMatrix «D» raw z seed sf ds b coord x x fr basis (a,(extChartAt IM x x,v,pulse.val))

/-- A single angular chart about a genuine defect-one mark. Its left line
is the annihilator of the actual original compression. On this chart the
simple-mark derivative is injective precisely when the reduced Schur
row has injective angular derivative. At a zero this gives the same
normalized projective test, without retaining an extra free left vector. -/
theorem originalPacket_simple_left_chart (x : M) (pulse : Icc lo hi) (a : Fin p → ℝ) (v₀ : Ang)
    (κ : ℝ) (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ sol)
    (href : ContMDiff IM 𝓘(ℝ,Ref) ∞ f) (inj : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Ref) f y))
    (one : finrank ℝ (Nrm x ⧸ (Bop (coord a) (liftMark x v₀ pulse)).range)=1) :
    ∃ (r k : ℕ) (basis : Basis (Fin (n-1)) ℝ (Nrm x)) (fr : Frames)
      (rows : (Fin r⊕Fin 1) ≃ Fin (n-1)) (cols : (Fin r⊕Fin k) ≃ Fin (2*n-1))
      (U : Set Ang), r+1=n-1 ∧ k=n+1 ∧ IsOpen U ∧ v₀∈U ∧
      let data := fun v => simplePacketBlocks rows cols (Matrix.of (angularPacketMatrix «D» raw z seed sf ds lo hi b coord x pulse a fr basis v))
      let left := fun v => SimpleLeft.pivotLeft (data v)
      let schur := rectangularNormal ∘ data
      ContDiffOn ℝ ∞ left U ∧ ContDiffOn ℝ ∞ schur U ∧ schur v₀=0 ∧
      ∀ v∈U, let T := Bop (coord a) (liftMark x v pulse)
        let l := packetLeftCovector basis rows (left v) 1
        let L := (InnerProductSpace.toDual ℝ (Nrm x)).symm l.toContinuousLinearMap
        (l (basis (rows (.inr 0)))=1) ∧
        ((∀ Q,inner ℝ L (T Q)=0) ↔ schur v=0) ∧
        (∀ ψ : Module.Dual ℝ (Nrm x), ψ.comp T=0 → ψ=ψ (basis (rows (.inr 0)))•l) ∧
        (Injective (fderiv ℝ (SimpleLeft.markedEquation data) (v,left v)) ↔ Injective (fderiv ℝ schur v)) := by
  let hx := mem_extChartAt_source (I := IM) x
  let foot (v : Ang) : Host := (extChartAt IM x x,v,pulse.val)
  obtain ⟨O,ho,here,sub,fr,_,ker,rowsSm,_⟩ := frames x x hx v₀ pulse
  have dim : finrank ℝ (Nrm x)=n-1 := referenceHorizontalNormal_finrank (I := IM) f
    (by simp [CriticalEmbedding.E]) x (inj x)
  let basis := Module.finBasisOfFinrankEq ℝ (Nrm x) dim
  let b₀ := Pi.basisFun ℝ (Fin (2*n-1))
  let A := angularPacketMatrix «D» raw z seed sf ds lo hi b coord x pulse a fr basis
  let T (v : Ang) := Bop (coord a) (liftMark x v pulse)
  have frAt (v : Ang) (hv : foot v∈O) :
      ∃ E : FC ≃ₗ[ℝ] (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε (liftMark x v pulse)).ker,
        LinearMap.toMatrix b₀ basis ((T v).comp E.toLinearMap)=Matrix.of (A v) := by
    obtain ⟨E,hE⟩ := originalFrameKernelEquiv «D» raw z m ρ θ d ds ε δ C code lo hi b x x hx v pulse fr hf hs
      (ker (foot v) hv).1 (ker (foot v) hv).2
    refine ⟨E,?_⟩
    ext i j
    have hit := projectedPacketMatrix_entry «D» raw z seed m ρ sf θ d ds ε δ C code lo hi b coord
      x x x hx v pulse fr basis hf E hE a i j
    rw [(Nrm x).orthogonalProjectionOnto_mem_subspace_eq_self] at hit
    exact hit.symm
  let A₀ := Matrix.of (A v₀)
  obtain ⟨E₀,mat₀⟩ := frAt v₀ here
  have sz : A₀.rank=finrank ℝ (T v₀).range := by
    rw [show A₀=LinearMap.toMatrix b₀ basis ((T v₀).comp E₀.toLinearMap) from mat₀.symm,
      Matrix.rank_eq_finrank_range_toLin _ basis b₀,Matrix.toLin_toMatrix,LinearMap.range_comp_of_range_eq_top _ E₀.range]
  have bill := (T v₀).range.finrank_quotient_add_finrank
  rw [one,dim] at bill
  have border : A₀.rank+1=n-1 := by omega
  obtain ⟨rows,cols,pivot₀⟩ := exists_simplePacketBlocks A₀ border
  let r := A₀.rank
  let k := 2*n-1-r
  let data (v : Ang) := simplePacketBlocks rows cols (Matrix.of (A v))
  let U := (foot ⁻¹' O) ∩ data ⁻¹' rectangularPivotOpen r 1 k
  have footSm : ContDiff ℝ ∞ foot := contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have openO : IsOpen (foot ⁻¹' O) := ho.preimage footSm.continuous
  have aSm : ContDiffOn ℝ ∞ A (foot ⁻¹' O) :=
    (projectedPacketMatrix_smooth «D» raw z seed sf ds b coord x x fr basis O sub rowsSm href inj).comp
      (contDiff_const.prodMk footSm).contDiffOn (fun _ h => ⟨mem_univ _,h⟩)
  let split : RectBlock (n-1) (2*n-1) →L[ℝ] RectangularData r 1 k :=
    (regroupRectangular r 1 k).comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
      (ContinuousLinearMap.proj (R := ℝ) (cols j)).comp (ContinuousLinearMap.proj (R := ℝ) (rows i)))
  have sm : ContDiffOn ℝ ∞ data (foot ⁻¹' O) := split.contDiff.comp_contDiffOn aSm
  have openU : IsOpen U := sm.continuousOn.isOpen_inter_preimage openO (isOpen_rectangularPivot r 1 k)
  have inU : v₀∈U := ⟨here,pivot₀⟩
  have sm' := sm.mono (show U⊆foot ⁻¹' O from inter_subset_left)
  have piv (v : Ang) (hv : v∈U) : data v∈rectangularPivotOpen r 1 k := hv.2
  have block (v : Ang) : Matrix.fromBlocks (Matrix.of (data v).1.1) (Matrix.of (data v).1.2.1)
      (Matrix.of (data v).1.2.2) (Matrix.of (data v).2)=(Matrix.of (A v)).submatrix rows cols := by
    ext i j
    cases i <;> cases j <;> rfl
  have zero₀ := ((rectangularNormalChartSpec (data v₀) pivot₀).1).mp
    (show _≤r by rw [block]; exact A₀.rank_submatrix_le rows cols)
  have sizeK : k=n+1 := by dsimp [k,r]; omega
  refine ⟨r,k,basis,fr,rows,cols,U,border,sizeK,openU,inU,?_,?_,zero₀,?_⟩
  · exact SimpleLeft.pivotLeft_contDiffOn.comp sm' piv
  · exact (contDiffOn_rectangularNormal r 1 k).comp sm' piv
  intro v hv T' l L
  obtain ⟨E,hE⟩ := frAt v hv.1
  let B := T'.comp E.toLinearMap
  have matrix : simplePacketBlocks rows cols (LinearMap.toMatrix b₀ basis B)=data v := by rw [hE]
  have kernel (ψ : Module.Dual ℝ (Nrm x)) : ψ.comp B=0 ↔ ψ.comp T'=0 := by
    constructor
    · intro h
      apply LinearMap.ext
      intro Q
      obtain ⟨u,rfl⟩ := E.surjective Q
      exact LinearMap.congr_fun h u
    · intro h
      exact LinearMap.ext fun u => LinearMap.congr_fun h (E u)
  have pivotB : simplePacketBlocks rows cols (LinearMap.toMatrix b₀ basis B)∈rectangularPivotOpen r 1 k := by
    rw [matrix]
    exact piv v hv
  have proj := packetLeftCovector_annihilators basis b₀ rows cols B pivotB
  rw [matrix] at proj
  refine ⟨proj.1,?_,fun ψ h => proj.2.2 ψ ((kernel ψ).mpr h),?_⟩
  · exact (packetLeftRiesz T' l).trans ((kernel l).symm.trans proj.2.1)
  · exact (SimpleLeft.markedEquation_simple_iff data U openU sm' piv v hv).2

end Physical

#print axioms SimpleLeft.markedEquation_simple_iff
#print axioms packetLeftCovector_annihilators
#print axioms originalPacket_simple_left_chart

end CriticalEmbedding.Coefficients.NativeStress
