import CriticalEmbedding.Installation.NativeIntrinsicShapeJets

noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.NativeIntrinsicShapeJets GlobalEmbedding.NormalPolar CriticalEmbedding.Installation.PolarGap
open CriticalEmbedding.Installation.NativeCircleAcceleration
open CriticalEmbedding.Installation.NativePhysicalShapeJets CriticalEmbedding.Installation.NativeShapeJetIdentity CriticalEmbedding.Installation.NativeTangentialLeakageJets
open CriticalEmbedding.Installation.NativeAccelerationJets
local notation "D" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "H" => D →L[ℝ] D →L[ℝ] V
private local instance : NormedAddCommGroup H := inferInstance
private local instance : NormedSpace ℝ H := inferInstance

private theorem constant_budget {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : ℕ) (S : Set D) (g : G) (hg : ‖g‖ ≤ 1) :
    WeightedJetBound J nativeScale S (fun _ => g) 1 := by
  refine ⟨zero_le_one,?_⟩
  intro j _ x _
  cases j with
  | zero => simpa [nativeScale] using hg
  | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]

-- Arbitrarily graded true circle with positive physical slope on the
-- half-width nonempty ball, with the normalized old fitted row zero.
example (J : ℕ) (φ : D →L[ℝ] ℝ) (hφ : ‖φ‖≤1) :
    ∃ K>0, ∃ δ>0, ∀ (L : ℝ), 0<L → L/2≤δ → ∀ (A : D →ₗᵢ[ℝ] V) (e p : V), ‖e‖≤1 → ‖p‖≤1 → e ∈ firstJetNormal A.toContinuousLinearMap → p ∈ firstJetNormal A.toContinuousLinearMap →
    let s : {r:ℝ // 0<r} := ⟨1/2,by norm_num⟩
    let θ := nativePhase (φ:D→ℝ) 0 s
    let Z := circlePosition (fun _=>1) θ (fun _=>e) (fun _=>p) 1
    let B := radialPurchase (fun _=>1) θ (fun _=>e) (fun _=>p)
    JetBudget J nativeScale (Metric.ball 0 1) (Metric.ball 0 1) (shapeError (A.toContinuousLinearMap:D→V) Z 0 s L B) (K*(1/2+L/2)) ∧
    let old := firstJetNormal (fderiv ℝ (nativePosition (A.toContinuousLinearMap:D→V) 0 s) 0)
    let Q := nativePosition (A.toContinuousLinearMap:D→V) 0 s + circlePosition (fun _=>1) θ (fun _=>e) (fun _=>p) (L*(1/2))
    let new := firstJetNormal (fderiv ℝ Q 0)
    ∀ v w : D, ∃ (hg : ‖new.starProjection-old.starProjection‖<1) (hm : B 0 v w∈old),
      shapeError (A.toContinuousLinearMap:D→V) Z 0 s L B 0 v w =
        (L*(1/2))⁻¹ • new.starProjection (hessian Q 0 v w) - (actualNormalPolarEquiv new old hg ⟨B 0 v w,hm⟩ : V) := by
  let O : Set D := Metric.ball 0 1
  let block : Set D := Metric.closedBall 0 1
  obtain ⟨K,hK,δ,hd,h⟩ := exists_intrinsic_shape_jets (N:=3) J (φ:D→ℝ) (S:=block) (Ω:=Set.univ)
    (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _) φ.contDiff.contDiffOn 1 1 zero_lt_one zero_le_one
  refine ⟨K,hK,δ,hd,?_⟩
  intro L hL hδ A e p he hp hne hnp s θ Z B
  let point := fun y : D => (0:D)+(s:ℝ) • y
  have hwin : ∀ x ∈ O, point x ∈ block := by
    intro x hx
    have hxn : ‖x‖ < 1 := by simpa [O,Metric.mem_ball,dist_zero_right] using hx
    simp only [point, block, Metric.mem_closedBall, dist_zero_right, zero_add,norm_smul,s]
    rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith
  let F := (A.toContinuousLinearMap : D → V)
  have fl : fderiv ℝ F = fun _ => A.toContinuousLinearMap := funext (fun _ => A.toContinuousLinearMap.fderiv)
  have jf (j : ℕ) (y : D) : (1:ℝ)^j*‖iteratedFDeriv ℝ (j+1) F y‖ ≤ 1 := by
    rw [← norm_iteratedFDeriv_fderiv,fl]
    cases j with
    | zero => simp
    | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  have fφ : fderiv ℝ (φ : D → ℝ) = fun _ => φ := funext (fun _ => φ.fderiv)
  have jφ (j : ℕ) (y : D) : (1:ℝ)^j*‖iteratedFDeriv ℝ (j+1) (φ : D→ℝ) y‖ ≤ 1 := by
    rw [←norm_iteratedFDeriv_fderiv,fφ]
    cases j with
    | zero => simpa using hφ
    | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  have b0 : JetBudget J nativeScale O O (0 : D → H) 0 := ⟨contDiffOn_const,le_rfl,fun j _ y _ => by simp⟩
  have old : oldRowError F 0 s L (0:D→H) = 0 := by
    funext y
    ext v w
    simp [oldRowError,fl]
  have z := h L hL 0 s nativeScale (by norm_num [s]) (by norm_num [s,nativeScale])
    (by linarith : L*(1/2:ℝ)≤δ) O Metric.isOpen_ball F (fun _=>1) (fun _=>e) (fun _=>p) (0:D→H) 0 hwin
    A.toContinuousLinearMap.contDiff.contDiffOn contDiffOn_const contDiffOn_const contDiffOn_const
    (fun y _ v => by simp [fl]) (fun j _ y _ => jf j (point y)) (constant_budget _ _ (1:ℝ) (by norm_num))
    (constant_budget _ _ e he) (constant_budget _ _ p hp) (fun j _ y _ => jφ j (point y))
    (fun _ _ _ _ => Submodule.zero_mem _) (fun y _ => by simpa only [fl] using And.intro hne hnp)
    (b0.le zero_le_one) (by rw [old]; exact b0)
  constructor
  · simpa only [O,F,Z,θ,B,Function.comp_def,nativeScale,s,div_one,zero_add,mul_one_div] using z.1
  · intro old Q new v w
    have hh := z.2 0 (Metric.mem_ball_self (by norm_num : (0:ℝ)<1)) v w
    simpa only [F,Z,θ,B,Q,new,old,Function.comp_def,s,zero_add] using hh

#print axioms CriticalEmbedding.Installation.NativeIntrinsicShapeJets.exists_intrinsic_shape_jets
