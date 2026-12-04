import CriticalEmbedding.Installation.NativePhysicalCircleShape
open CriticalEmbedding.Installation.NativePhysicalCircleShape

noncomputable section
open Manifold GlobalEmbedding.NormalPolar
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeCircleStage CriticalEmbedding.Installation.NativeCircleAcceleration
open CriticalEmbedding.Installation.NativeCircleLeakage CriticalEmbedding.Installation.NativeCircleShapeStep
open CriticalEmbedding.Installation.PolarGap

local notation "D" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 3)

-- At width 1/2, slope 1/12 and an isometric old chart, a linear material
-- covector with k(v)=1 produces the nonzero modeled radial vector e/24.
example (F : D →ₗᵢ[ℝ] V) (k : D →L[ℝ] ℝ) (e p : V) (v : D)
    (hv : ‖v‖ ≤ 1) (hkv : k v = 1) (hk : ‖k‖ ≤ 1) (he : ‖e‖ = 1) (hp : ‖p‖ ≤ 1)
    (hne : e ∈ firstJetNormal F.toContinuousLinearMap) (hnp : p ∈ firstJetNormal F.toContinuousLinearMap) :
    let P := (F.toContinuousLinearMap : D → V)
    let Z := circlePosition (fun _=>1) k (fun _=>e) (fun _=>p) (1/24)
    let K := firstJetNormal (fderiv ℝ P 0)
    let N := firstJetNormal (fderiv ℝ (P+Z) 0)
    let B := (1/24:ℝ) • e
    B ≠ 0 ∧ ∃ (hclose : ‖N.starProjection-K.starProjection‖ < 1) (hmem : B ∈ K),
      ‖oldProjected (P+Z) 0 v v - (actualNormalPolarEquiv N K hclose ⟨B,hmem⟩ : V)‖ / (1/24) ≤ 28/3 := by
  intro P Z K N B
  have hBe : B ≠ 0 := by
    change (1/24:ℝ) • e ≠ 0
    apply smul_ne_zero (by norm_num)
    intro h
    simp [h] at he
  refine ⟨hBe,?_⟩
  let s : {r : ℝ // 0<r} := ⟨1/2,by norm_num⟩
  have native : nativePosition P 0 s = P := by
    funext y
    simp [P,nativePosition,smul_smul,s.property.ne']
  have hflat : fderiv ℝ P = fun _ => F.toContinuousLinearMap :=
    funext (fun _ => F.toContinuousLinearMap.fderiv)
  have kflat : fderiv ℝ (k : D → ℝ) = fun _ => k := funext (fun _ => k.fderiv)
  have hx : ∀ y ∈ (Set.univ : Set D), (0:D)+(s:ℝ) • y ∈ (Set.univ : Set D) := by simp
  have vel : ‖fderiv ℝ (circlePosition (fun _:D=>1) k (fun _=>e) (fun _=>p) 1) 0‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [circle_velocity _ _ _ _ _ _ _ (differentiableAt_const _) k.differentiableAt
      (differentiableAt_const _) (differentiableAt_const _)]
    simp [NativeCircleStage.principal,remainder,primitiveRemainder,primitiveTangent,mvfderiv_const,k.fderiv]
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans
      ((mul_one _).le.trans ((k.le_opNorm u).trans (by simpa using mul_le_mul_of_nonneg_right hk (norm_nonneg u))))
  have nphase : nativePhase (k:D→ℝ) 0 s = k := by
    funext y
    simp [nativePhase,s.property.ne']
  have cb {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : G) (bg : ‖g‖ ≤ 1)
      (S : Set D) : WeightedJetBound 2 DonorGramJets.nativeScale S (fun _=>g) 1 := by
    refine ⟨zero_le_one,?_⟩
    intro j _ _ _
    cases j with
    | zero => simpa using bg
    | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  have price := physical_circle_shape P (fun _=>1) k (fun _=>e) (fun _=>p) 0 0 v v
    s DonorGramJets.nativeScale (by norm_num [s,DonorGramJets.nativeScale]) Set.univ Set.univ
    isOpen_univ isOpen_univ (Set.mem_univ _) hx F.toContinuousLinearMap.contDiff.contDiffOn contDiffOn_const
    k.contDiff.contDiffOn contDiffOn_const contDiffOn_const hv hv (1/12) 1 1 0 0 1 0
    (by norm_num) zero_lt_one zero_le_one (0:V)
  dsimp only at price
  simp only [native,nphase,Function.comp_def,smul_zero,zero_add] at price
  have out := price
    (fun u => by simp [hflat,F.norm_map]) vel (by norm_num [s]) (by simp [oldTangential,hessian,hflat])
    (Submodule.zero_mem _) (by simpa [hflat] using hne) (by simpa [hflat] using hnp)
    (by simp [oldProjected,hflat]) (by simp) (cb (1:ℝ) (by norm_num) _) (cb e he.le _) (cb p hp _)
    (by simpa only [k.fderiv] using hk)
    (by rw [← norm_iteratedFDeriv_fderiv (n:=1),kflat]; simp)
  simp only [actualNormalPolarEquiv_coe, native, nphase] at out
  norm_num [P,Z,K,N,B,primitiveCircle,k.fderiv,hkv,s,DonorGramJets.nativeScale] at out ⊢
  exact out

#print axioms CriticalEmbedding.Installation.NativePhysicalCircleShape.native_column_bounds
#print axioms CriticalEmbedding.Installation.NativePhysicalCircleShape.physical_circle_shape
