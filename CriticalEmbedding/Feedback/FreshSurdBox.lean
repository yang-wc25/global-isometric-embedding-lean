import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling
import CriticalEmbedding.Endpoint.NativeOrdinaryRecursionFamily

/-! A stage-dependent full angular clearance at the registered surd.
There is no irrationality assertion at a translated draw. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1
open Convergence Convergence.Smoothing Endpoint.PrimaryGaussianTransport CriticalEmbedding.Coefficients.Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open Metric GlobalEmbedding.Upgrade CriticalEmbedding.SignedPencils.P04
open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.Elementwise
open Module CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

theorem fresh_stage_surd_floor (q : ℚ) (K : ℕ) :
    ∃ ε > (0:ℝ), ∃ κ > (0:ℝ), ∀ x : ℝ, |x - quadraticSurd q| ≤ ε →
      ∀ i ≤ K, ∀ j ≤ K, κ ≤ |((i:ℝ)+1)*x - ((j:ℝ)+1)| := by
  let Z := Fin (K+1) × Fin (K+1)
  let cost := fun l : Z => |((l.1.val:ℝ)+1)*quadraticSurd q - ((l.2.val:ℝ)+1)|
  obtain ⟨l,_,best⟩ := Finset.exists_min_image Finset.univ cost Finset.univ_nonempty
  have pos : 0 < cost l := by
    unfold cost
    refine abs_pos.mpr ?_
    intro e
    have no := (quadraticSurd_irrational q).ne_rat
      (((l.2.val:ℚ)+1)/((l.1.val:ℚ)+1))
    apply no
    push_cast
    rw [eq_div_iff (by positivity : (l.1.val:ℝ)+1 ≠ 0),mul_comm]
    exact sub_eq_zero.mp e
  let δ := cost l / 2
  have dp : 0 < δ := half_pos pos
  have kp : 0 < (K:ℝ)+1 := by positivity
  refine ⟨δ/((K:ℝ)+1),div_pos dp kp,δ,dp,?_⟩
  intro x hx i hi j hj
  let a : Z := (⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩)
  have lower : cost l ≤ |((i:ℝ)+1)*quadraticSurd q - ((j:ℝ)+1)| :=
    best a (Finset.mem_univ _)
  have loss : |((i:ℝ)+1)*(x-quadraticSurd q)| ≤ δ := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)+1),mul_comm]
    exact (mul_le_mul_of_nonneg_left
      (show (i:ℝ)+1 ≤ (K:ℝ)+1 by gcongr)
      (abs_nonneg _)).trans ((le_div_iff₀ kp).mp hx)
  have tr := abs_sub (((i:ℝ)+1)*x - ((j:ℝ)+1)) (((i:ℝ)+1)*(x-quadraticSurd q))
  rw [show ((i:ℝ)+1)*x - ((j:ℝ)+1) - ((i:ℝ)+1)*(x-quadraticSurd q) =
    ((i:ℝ)+1)*quadraticSurd q - ((j:ℝ)+1) by ring] at tr
  unfold δ at loss ⊢
  linarith


private theorem fresh_uniform_surd_tube
    {B C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (I : Set B) (L₀ : Set C) (ci : IsCompact I) (cl : IsCompact L₀)
    (cap : ℝ) (cp : 0 < cap) (q : ℚ) (N : ℕ) (R σ : ℝ) (rp : 0 < R) (sp : 0 < σ)
    (f : C × B → ℝ) (center : ∀ w ∈ I, f (0,w) = quadraticSurd q)
    (smooth : ∀ w ∈ I, ∀ u ∈ Icc (0:ℝ) cap, ∀ θ ∈ L₀, ContDiffAt ℝ ∞ f (u • θ,w)) :
    ∃ h₀ > (0:ℝ), ∃ floor > (0:ℝ), ∀ a ∈ Ioc (0:ℝ) h₀,
      ∀ u ∈ Icc (0:ℝ) (R*a^σ), u ≤ cap ∧
      ∀ w ∈ I, ∀ θ ∈ L₀,
        ContDiffAt ℝ ∞ f (u • θ,w) ∧
        ∀ i ≤ N, ∀ j ≤ N,
          floor ≤ |((i:ℝ)+1)*f (u • θ,w) - ((j:ℝ)+1)| := by
  obtain ⟨ε,ep,κ,kp,avoid⟩ := fresh_stage_surd_floor q N
  let U := Icc (0:ℝ) cap ×ˢ (I ×ˢ L₀)
  let sh := fun p : ℝ × B × C => (p.1 • p.2.2,p.2.1)
  have cu : IsCompact U := isCompact_Icc.prod (ci.prod cl)
  have cont : ContinuousOn (f ∘ sh) U := by
    rintro ⟨u,w,θ⟩ ⟨hu,hw,hθ⟩
    have reg : ContinuousAt f (sh (u,w,θ)) := (smooth w hw u hu θ hθ).continuousAt
    have sm : Continuous sh := by unfold sh; fun_prop
    exact (reg.comp (show ContinuousAt sh (u,w,θ) from sm.continuousAt)).continuousWithinAt
  have uc : UniformContinuousOn (f ∘ sh) U := cu.uniformContinuousOn_of_continuous cont
  obtain ⟨η,hη,move⟩ := (Metric.uniformContinuousOn_iff (s:=U) (f:=f ∘ sh)).mp uc ε ep
  let b := min cap (η / 2)
  have bp : 0 < b := lt_min cp (half_pos hη)
  let a₀ := (b/R)^(σ⁻¹)
  have ap : 0 < a₀ := Real.rpow_pos_of_pos (div_pos bp rp) _
  refine ⟨a₀,ap,κ,kp,?_⟩
  intro a ha u hu
  have cut : u ≤ b := by
    apply hu.2.trans
    rw [mul_comm]
    apply (le_div_iff₀ rp).mp
    refine (Real.rpow_le_rpow ha.1.le ha.2 sp.le).trans_eq ?_
    unfold a₀
    rw [←Real.rpow_mul (div_pos bp rp).le,inv_mul_cancel₀ sp.ne',Real.rpow_one]
  have bound := cut.trans (min_le_left _ _)
  refine ⟨bound,?_⟩
  intro w hw θ hθ
  have diff : dist (u,w,θ) ((0:ℝ),w,θ) < η := by
    have du : u < η := (cut.trans (min_le_right _ _)).trans_lt (half_lt_self hη)
    simpa [Prod.dist_eq,Real.dist_eq,abs_of_nonneg hu.1,max_eq_left hu.1] using du
  have z : ((0:ℝ),w,θ) ∈ U := ⟨⟨le_rfl,cp.le⟩,hw,hθ⟩
  have y : (u,w,θ) ∈ U := ⟨⟨hu.1,bound⟩,hw,hθ⟩
  have close : dist (f (u • θ,w)) (f ((0:ℝ) • θ,w)) < ε := move _ y _ z diff
  rw [zero_smul,center w hw,Real.dist_eq] at close
  exact ⟨smooth w hw u ⟨hu.1,bound⟩ θ hθ,avoid _ close.le⟩

variable {n h : ℕ} {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

local notation "Model" => CriticalEmbedding.E n
variable {r : ℕ} {A P K κ : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]

local notation "JOut" => CriticalEmbedding.E h
local notation "JRaw" => (A × ((Fibre →L[ℝ] JOut) × (Model →L[ℝ] Fibre →L[ℝ] JOut)))
variable (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (metric : Fibre ≃L[ℝ] (StrongDual ℝ Fibre))
  (basis : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  {C₀ : Fibre →L[ℝ] (CriticalEmbedding.E h)} {dC₀ : (CriticalEmbedding.E n) →L[ℝ] Fibre →L[ℝ] (CriticalEmbedding.E h)}
  (src : NativeCubicCenter r tensor metric basis C₀ dC₀ P K κ)
  (cell : NativeMarkedCell r A P (CriticalEmbedding.E n) Fibre (CriticalEmbedding.E h) (Fin n))

/-- Evaluate the *original* native pencil, including its left pair and
its shape derivative. Neither the observer basis nor any reconstructed
Gaussian is re-elected. -/
def freshCellRate (p : (NativeMarkSource r cell.d) × JRaw) : ℝ :=
  let mark := (p.2,cell.sectionPoint p.2 + p.1)
  nativePhysicalRatio tensor metric basis p.2.2.1 p.2.2.2
    (src.chart (1,cell.angle mark)) (cell.right mark) (cell.left mark) (cell.hessian mark)

/-- The *same* surd is fixed at every raw jet in the paid open
tube. In particular this is not an assertion about an arbitrary family
of resonant points selected from unrelated cells. -/
theorem freshCellRate_eq
    (L₀ : Set (NativeMarkSource r cell.d)) (μ : Measure (NativeMarkSource r cell.d))
    {w : JRaw} (paid : cell.works tensor metric basis src μ L₀ w) :
    freshCellRate tensor metric basis src cell (0,w) = quadraticSurd cell.surd := by
  obtain ⟨_,_,_,_,_,_,value,_⟩ := paid
  simp only [freshCellRate,add_zero]
  exact value

theorem freshCellRate_smooth
    (L₀ : Set (NativeMarkSource r cell.d)) (μ : Measure (NativeMarkSource r cell.d))
    {w : JRaw} (paid : cell.works tensor metric basis src μ L₀ w)
    (a : (NativeMarkSource r cell.d)) (hit : (w,cell.sectionPoint w + a) ∈ cell.guard) :
    ContDiffAt ℝ ∞ (freshCellRate tensor metric basis src cell) (a,w) := by
  let point := fun q : (NativeMarkSource r cell.d) × JRaw => (q.2,cell.sectionPoint q.2 + q.1)
  have sec : ContDiffAt ℝ ∞ (fun q : (NativeMarkSource r cell.d) × JRaw => cell.sectionPoint q.2) (a,w) :=
    paid.2.1.comp (a,w) contDiffAt_snd
  have reg : ContDiffAt ℝ ∞ point (a,w) :=
    contDiffAt_snd.prodMk (sec.add contDiffAt_fst)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sample,_⟩ := paid
  exact ((sample (point (a,w)) hit).2).comp (a,w) reg

/-- Uniform over the whole *openly tilted* physical law on a preselected
compact raw box.  Both the tolerance and the divisor floor are chosen
before any state, center, cubature address, or observer. -/
theorem freshCellRate_stage
    (L₀ : Set (NativeMarkSource r cell.d)) (μ : Measure (NativeMarkSource r cell.d))
    (I : Set JRaw) (ci : IsCompact I)
    (paid : ∀ w ∈ I, cell.works tensor metric basis src μ L₀ w)
    (cap : ℝ) (cp : 0 < cap) (cl : IsCompact L₀)
    (gate : ∀ w ∈ I, ∀ u ∈ Icc (0:ℝ) cap, ∀ θ ∈ L₀,
      (w,cell.sectionPoint w + u • θ) ∈ cell.guard)
    (s : ℕ) (R σ : ℝ) (rp : 0 < R) (sp : 0 < σ) :
    let f := freshCellRate tensor metric basis src cell
    ∃ h₀ > (0:ℝ), ∃ floor > (0:ℝ), ∀ a ∈ Ioc (0:ℝ) h₀,
      ∀ u ∈ Icc (0:ℝ) (R*a^σ), u ≤ cap ∧
      ∀ w ∈ I, ∀ θ ∈ L₀,
        ContDiffAt ℝ ∞ f (u • θ,w) ∧
        ∀ i ≤ 3*s+n, ∀ j ≤ 3*s+n,
          floor ≤ |((i:ℝ)+1)*f (u • θ,w) - ((j:ℝ)+1)| := by
  intro f
  exact fresh_uniform_surd_tube I L₀ ci cl cap cp cell.surd (3*s+n) R σ rp sp f
    (fun w hw => freshCellRate_eq tensor metric basis src cell L₀ μ (paid w hw))
    (fun w hw u hu θ hθ => freshCellRate_smooth tensor metric basis src cell L₀ μ
      (paid w hw) (u • θ) (gate w hw u hu θ hθ))

section Reading
variable {b : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {F : M → CriticalEmbedding.E (criticalDim n)}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  {N : NormalMeanChart Fibre b F e σ} {x₀ : CriticalEmbedding.E n}
  {c : KernelAtlasChart N.row (N.row x₀).ker x₀}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (T : OrdinaryRecursionMaterial N c Z)
  {J : Type*} [Fintype J] [DecidableEq J] (basis₀ : Module.Basis J ℝ (N.row x₀).ker)

/-- No separation assumption on the selected nodes. The compact box
has already paid the same lower bound simultaneously for *every*
angular direction and the whole connecting segment. -/
theorem fresh_stage_divisors (sub : c.domain ⊆ N.domain) (p : Z) (hp : p ∈ T.domain)
    (s : ℕ) {δ : ℝ} (dp : 0 < δ)
    (reserve : ∀ i ≤ 3*s+n, ∀ j ≤ 3*s+n,
      δ ≤ |((i:ℝ)+1)*T.originalRate p - ((j:ℝ)+1)|) :
    T.Divisors basis₀ s p ∧
      ∀ i ≤ 3*s+n, ∀ j ≤ 3*s+n,
        |T.branchMinus basis₀ p| * δ ≤
        |((i:ℝ)+1)*T.branchPlus basis₀ p+((j:ℝ)+1)*T.branchMinus basis₀ p| := by
  have mn := (T.ordinary_branches basis₀ sub).2.2 p hp
  have mp : 0 < |T.branchMinus basis₀ p| := abs_pos.mpr mn.ne
  have paid (i : ℕ) (hi : i ≤ 3*s+n) (j : ℕ) (hj : j ≤ 3*s+n) :
      |T.branchMinus basis₀ p| * δ ≤
        |((i:ℝ)+1)*T.branchPlus basis₀ p+((j:ℝ)+1)*T.branchMinus basis₀ p| := by
    apply (mul_le_mul_of_nonneg_left (reserve i hi j hj) mp.le).trans_eq
    have row :
        |T.branchMinus basis₀ p| * (((i:ℝ)+1)*T.originalRate p - ((j:ℝ)+1)) =
        ((i:ℝ)+1)*T.branchPlus basis₀ p+((j:ℝ)+1)*T.branchMinus basis₀ p := by
      rw [T.originalRate_eq basis₀ sub p hp,abs_of_neg mn]
      field_simp [mn.ne] <;> ring
    rw [← row,abs_mul,abs_of_pos mp]
  refine ⟨?_,paid⟩
  intro i hi j hj
  exact abs_pos.mp ((mul_pos mp dp).trans_le (paid i hi j hj))

end Reading

#print axioms fresh_stage_surd_floor
#print axioms freshCellRate_stage
#print axioms fresh_stage_divisors
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
