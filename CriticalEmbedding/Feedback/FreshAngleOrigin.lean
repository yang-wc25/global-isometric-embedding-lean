import CriticalEmbedding.Endpoint.NativeRecursionJetBudget

noncomputable section
open Set Function Filter Manifold MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology BigOperators NNReal Matrix ComplexOrder MatrixOrder InnerProductSpace
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.NewBatch09
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open Endpoint.PrimaryGaussianTransport Endpoint.PhysicalSiteSampling
open Matrix
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 180000

variable {n h : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {F : M → CriticalEmbedding.E (criticalDim n)}
  {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  {N : NormalMeanChart S h F chart σ} {o : CriticalEmbedding.E n}
  {c : KernelAtlasChart N.row (N.row o).ker o}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {κ ν τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] [Fintype τ]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "ColX" => Fin n → MvPolynomial (Fin n) ℂ
local notation "e₀" => EuclideanSpace.basisFun (Fin n) ℝ
local notation "std" => EuclideanSpace.equiv (Fin n) ℝ

private theorem read_last_row {P : Type*} (fs : List (P → ColX))
    (p : P) (b : ℂ) (seed : ColX) (rest : List ColX)
    (read : fs.map (fun f => f p) = normalizeHistory b (rest ++ [seed]))
    (val : ColX → Fin 3 → ℂ) :
    (∑ u : Fin fs.length × Fin 3, (0:ℂ)^(positiveGrade fs u.1) *
       (0:ℂ)^u.2.val * val (fs.get u.1 p) u.2) = val seed 0 := by
  have push (xs : List (P → ColX)) :
      waveValue (0:ℂ) (fun f => val (f p) 0) xs =
        waveValue (0:ℂ) (fun v => val v 0) (xs.map (fun f => f p)) := by
    induction xs with
    | nil => rfl
    | cons f xs ih => simp only [List.map_cons,waveValue,List.length_map,ih]
  have last (xs : List ColX) :
      waveValue (0:ℂ) (fun v => val v 0) (normalizeHistory b (xs ++ [seed])) = val seed 0 := by
    induction xs with
    | nil => simp [normalizeHistory,waveValue]
    | cons v xs ih =>
      have ne : (normalizeHistory b (xs ++ [seed])).length ≠ 0 := by simp [normalizeHistory_length]
      rw [List.cons_append,normalizeHistory,waveValue,zero_pow ne,zero_smul,zero_add,ih]
  rw [Fintype.sum_prod_type]
  calc
    _ = waveValue (0:ℂ) (fun f => val (f p) 0) fs := by
      rw [waveValue_fin]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Fin.sum_univ_three]
      simp
    _ = _ := by rw [push,read,last]

private theorem rebase_last_row {τ : Type*} [Fintype τ]
    (ambient : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ : ℝ) (G : X → Y) (frame : X → CriticalEmbedding.E h →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E h →L[ℝ] CriticalEmbedding.E h)
    (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ X)
    (r : Fin 2 → StrongDual ℝ X) (z y : X) (d : ℕ) (a : Fin (criticalDim n)) :
    let A := normalSynthesisMap j μ G frame strength z
    let g := fun i : Fin 2 => A (mixedStressCovector j ξ (r i)) a
    let seed := rankOne (nativeRightColumn r) (1 : MvPolynomial (Fin n) ℂ)
    MvPolynomial.eval (fun i => (y i:ℂ))
      (rebasePolynomial (d+1) (normalizedPhysicalMatrix H)
        (nativeReceiverPolynomial ambient j μ G frame strength H ξ z a seed 0)) =
      Complex.I * ((g 0:ℂ) + (g 1:ℂ)*Complex.I) := by
  intro A g seed
  let rows := nativeAmbientRows ambient j μ G frame strength
  let T₀ := physicalStressArrays j G rows ξ
  have small : ∀ i,(seed i).totalDegree ≤ d := by
    intro i
    simp [seed,rankOne,MvPolynomial.totalDegree_C]
  have deg := receiverPolynomial_degree T₀ H (tangentialReceiver μ G) z a d seed small 0
  rw [rebasePolynomial_eval (d+1) (normalizedPhysicalMatrix H)
    (nativeReceiverPolynomial ambient j μ G frame strength H ξ z a seed 0) deg y]
  let arg := fun i => ∑ l,(normalizedPhysicalMatrix H i l:ℂ)*(y l:ℂ)
  change MvPolynomial.eval arg
    (MvPolynomial.C Complex.I * ∑ i,MvPolynomial.C (T₀.carrier z a i)*seed i) = _
  simp only [seed,rankOne,mul_one,map_mul,map_sum,MvPolynomial.eval_C]
  change Complex.I * (physicalKernelSymbol j rows ξ z *ᵥ nativeRightColumn r) a = _
  rw [native_symbol_mul_right]
  have pair (i : Fin 2) : mixedStressCovector j ξ (r i) (rows z a) = g i :=
    ambientStressRow_read ambient A a _
  rw [pair 0,pair 1]

private theorem normal_identity (N : NormalMeanChart S h F chart σ)
    (z : X) (hz : z ∈ N.domain) (reg : ContDiffAt ℝ ∞ (F ∘ (chart.symm : X → M)) z)
    (ξ r : StrongDual ℝ X) (null : r ∈ (mixedStressPencil N.stress (N.row z) ξ).ker) :
    normalSynthesisMap N.stress σ (F ∘ (chart.symm : X → M)) N.frame
      (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) z (mixedStressCovector N.stress ξ r) =
      N.groundVector z ξ r := by
  let G := F ∘ (chart.symm : X → M)
  let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
  have row := normalChart_physical_shape N z hz reg
  let R := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have co := native_ground_row_metric N.stress (N.row z) (N.onto z hz)
    R (N.metric z) (fun q hq => real_inner_self_pos.mpr hq) (N.positive z hz) ξ r null
  change N.frame z ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm
    (metricRowCoefficient R (physicalMaterialShapeRow N.stress σ G N.frame str z)
      (mixedStressCovector N.stress ξ r))) =
    N.frame z ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm
      (metricRowCoefficient (N.metric z) (N.row z) (mixedStressCovector N.stress ξ r)))
  rw [← row,co]

private theorem origin_pair {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (lift : X →L[ℝ] P) (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ X)
    (width weight : P → ℝ) (f : Fin (criticalDim n) → P × X → ℂ)
    (p : P) (y : X) (zero : width p = 0) (v w : Y)
    (seed : ∀ a, f a (p,y) = Complex.I * ((v a:ℂ)+(w a:ℂ)*Complex.I)) (i l : Fin n) :
    mixedSlowEnergy lift H ξ width weight f i l (p,y) =
      weight p * ((1/2:ℝ) * Real.exp (-(primaryHessian (H p) y y).im) *
        (‖v‖^2 + ‖w‖^2) * ξ p (e₀ i) * ξ p (e₀ l)) := by
  let speed := fun a => mixedSlowVelocity lift H ξ width (f a) (p,y)
  have vel (a : Fin (criticalDim n)) (j : Fin n) :
      speed a j = Complex.I * (ξ p (e₀ j):ℂ) * (Complex.I * ((v a:ℂ)+(w a:ℂ)*Complex.I)) := by
    simp [speed,mixedSlowVelocity,zero,seed a]
  have entry (a : Fin (criticalDim n)) :
      (speed a i).re*(speed a l).re+(speed a i).im*(speed a l).im =
        (v a * v a + w a * w a) * ξ p (e₀ i) * ξ p (e₀ l) := by
    rw [vel a i,vel a l]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have norm (u : Y) : (∑ a, u a * u a) = ‖u‖^2 := by
    simpa only [PiLp.inner_apply,Real.inner_apply] using real_inner_self_eq_norm_sq u
  change weight p * ((1/2:ℝ) * ∑ a,
    ((speed a i).re*(speed a l).re + (speed a i).im*(speed a l).im)) *
      Real.exp (-(2 * primaryDamping (H p) y)) = _
  have damp : 2 * primaryDamping (H p) y = (primaryHessian (H p) y y).im := by
    unfold primaryDamping
    ring
  simp only [entry,← Finset.sum_mul,Finset.sum_add_distrib,norm,damp] <;> ring


/-- Zero-ratio value of the actual receiver on the ordinary graph, not
an independent energy law. Any presentation of the same buffered list
can be used, including a material board in a larger parameter space. -/
theorem fresh_origin_measured {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (ambient : Module.Basis τ ℝ S)
    (T:OrdinaryRecursionMaterial N c Z)
    (basis : Module.Basis κ ℝ (N.row o).ker) (probe : Matrix ν κ ℂ)
    (cols : Matrix (Fin n) ν ℂ) (s : ℕ)
    (sub : c.domain ⊆ N.domain) (regular : ContDiffOn ℝ ∞ (F ∘ (chart.symm : X → M)) N.domain)
    (q : Z) (hq : q∈T.domain) (b : ℝ)
    (H:P→Matrix (Fin n) (Fin n) ℂ) (ξ:P→StrongDual ℝ X) (fs : List (P → ColX))
    (p:P) (sameH : H p = T.hessian q) (sameξ : ξ p = T.frequency q)
    (read : fs.map (fun f=>f p) = normalizeHistory (b:ℂ) (T.history basis probe cols s q hq))
    (a l : Fin n) (y : X) :
    let z := T.center q
    let E := ratioReceiverEnergy ambient N.stress σ (F ∘ (chart.symm : X → M))
      N.frame (fun _=>ContinuousLinearMap.id ℝ (CriticalEmbedding.E h))
      H ξ fs (fun _=>b) (fun _=>1) (3*s) a l
    E (((0,p),z),y) = Real.exp (-(primaryHessian (T.hessian q) y y).im) *
      ((1/2:ℝ)*N.groundEnergy z (T.frequency q) (T.rightMark q 0) (T.rightMark q 1) *
        (T.frequency q (e₀ a) * T.frequency q (e₀ l))) := by
  intro z E
  let r := T.rightMark q
  let G := F ∘ (chart.symm : X → M)
  let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
  let U := (ℝ × P) × X
  let wid := fun u:U=>u.1.1*b
  let v₀ : U := ((0,p),z)
  let I := Fin fs.length × Fin 3
  let raw := fun (u : I) (i : Fin (criticalDim n)) (v : U) =>
    markedReceiverRow ambient N.stress σ G N.frame str H ξ (fs.get u.1) (3*s) i u.2 (v.1.2,v.2)
  let f := mixedAmplitude (fun u : I => positiveGrade fs u.1) (fun u => u.2.val) wid
    (fun x => x.1.1) raw
  have hz : z ∈ N.domain := sub (T.center_inside hq)
  let g := fun i : Fin 2 => N.groundVector z (ξ p) (r i)
  have ground (i : Fin 2) :
      normalSynthesisMap N.stress σ G N.frame str z (mixedStressCovector N.stress (ξ p) (r i)) = g i :=
    normal_identity N z hz (regular.contDiffAt (N.openDomain.mem_nhds hz)) (ξ p) (r i)
      (by rw [sameξ];exact (T.sample q hq).1 i)
  have seed (i : Fin (criticalDim n)) :
      f i (v₀,y) = Complex.I * ((g 0 i:ℂ)+(g 1 i:ℂ)*Complex.I) := by
    obtain ⟨rest,eq⟩ := whitened_seed_retained (T.operator basis q hq)
      (T.symbol basis q) (T.left basis q) r (T.projected basis q) s (T.sectionAt basis probe cols q)
    have same : T.history basis probe cols s q hq =
        rest ++ [rankOne (nativeRightColumn r) (1 : MvPolynomial (Fin n) ℂ)] := by
      have hs : rankOne (nativeRightColumn r) (1 : MvPolynomial (Fin n) ℂ) =
          (fun i=>MvPolynomial.C (nativeRightColumn r i)) := by funext i; exact mul_one _
      rw [hs]
      exact eq
    rw [same] at read
    let v := fun (k : ColX) (j : Fin 3) => MvPolynomial.eval (fun l => (y l:ℂ))
      (rebasePolynomial (3*s+1) (normalizedPhysicalMatrix (H p))
        (nativeReceiverPolynomial ambient N.stress σ G N.frame str (H p) (ξ p) z i k j))
    have last := read_last_row fs p (b:ℂ) _ rest read v
    have val := rebase_last_row ambient N.stress σ G N.frame str (H p) (ξ p) r z y (3*s) i
    dsimp only at val
    rw [ground 0,ground 1] at val
    refine Eq.trans ?_ (last.trans val)
    have hz' : wid v₀ = 0 := zero_mul b
    have ht : v₀.1.1 = 0 := rfl
    simp only [f,mixedAmplitude,hz',ht,Complex.ofReal_zero] <;> rfl
  have eq := origin_pair receiverLift (fun x:U=>H x.1.2) (fun x=>ξ x.1.2)
    wid (fun _=>1) f v₀ y (zero_mul b) (g 0) (g 1) seed a l
  refine Eq.trans eq ?_
  change 1*((1/2:ℝ)*Real.exp (-(primaryHessian (H p) y y).im) *
      N.groundEnergy z (ξ p) (r 0) (r 1)*(ξ p (e₀ a))*(ξ p (e₀ l)))=_
  rw [sameH,sameξ]
  unfold r
  ring

private theorem damping_is_native (H:Matrix (Fin n) (Fin n) ℂ) (y:X) :
    (primaryHessian H y y).im = markHessianForm H std Complex.imCLM y y := by
  rw [markHessianForm_apply,primaryHessian_apply]
  change _ = (materialPhaseBilinear H (std y) (std y)).im
  simp [materialPhaseBilinear,smul_eq_mul,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]

/-- Integrate over the same Y-offset and angular law as the positive
width calculation. The zero term is the unmodified chart column of
the same marks, not a second choice of the finite angular measure. -/
theorem fresh_origin_integral {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {Θ:Type*} [MeasurableSpace Θ] (law:Measure Θ) [IsFiniteMeasure law]
    (ambient : Module.Basis τ ℝ S) (T:OrdinaryRecursionMaterial N c Z)
    (basis : Module.Basis κ ℝ (N.row o).ker) (probe : Matrix ν κ ℂ)
    (cols : Matrix (Fin n) ν ℂ) (s : ℕ)
    (sub : c.domain ⊆ N.domain) (regular : ContDiffOn ℝ ∞ (F ∘ (chart.symm : X → M)) N.domain)
    (z:X) (q : Θ→Z) (hq : ∀ θ,q θ∈T.domain) (same:∀θ,T.center (q θ)=z) (b : ℝ)
    (H:P→Matrix (Fin n) (Fin n) ℂ) (ξ:P→StrongDual ℝ X) (fs : List (P → ColX))
    (p:Θ→P) (sameH : ∀ θ,H (p θ) = T.hessian (q θ)) (sameξ : ∀ θ,ξ (p θ) = T.frequency (q θ))
    (read : ∀ θ,fs.map (fun f=>f (p θ)) = normalizeHistory (b:ℂ)
      (T.history basis probe cols s (q θ) (hq θ)))
    (a l : Fin n) (price : ℝ) :
    let E := ratioReceiverEnergy ambient N.stress σ (F ∘ (chart.symm : X → M))
      N.frame (fun _=>ContinuousLinearMap.id ℝ (CriticalEmbedding.E h))
      H ξ fs (fun _=>b) (fun _=>1) (3*s) a l
    let source := fun (x:X × Θ)=>price*E (((0,p x.2),z),x.1)
    let mark := fun θ=> N.complexColumnMark z (T.frequency (q θ)) (T.rightMark (q θ) 0)
      (T.rightMark (q θ) 1) (nativeGaussianMass (markHessianForm (T.hessian (q θ)) std Complex.imCLM))
    Integrable source ((volume:Measure X).prod law) →
    (∫ x, source x ∂((volume:Measure X).prod law)) =
      price * ∫ θ, N.primaryIntegrand z (mark θ) (N.stress.symm
        (symmetricSquareProduct X (e₀ a) (e₀ l))) ∂law := by
  intro E source mark pay
  rw [integral_prod_symm source pay,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ ?_
  intro θ
  let Q := markHessianForm (T.hessian (q θ)) std Complex.imCLM
  let v := T.frequency (q θ)
  let C := (1/2:ℝ)*N.groundEnergy z v (T.rightMark (q θ) 0) (T.rightMark (q θ) 1) *
    (v (e₀ a) * v (e₀ l))
  have eq : (fun y:X=>source (y,θ)) = fun y:X=>price*(Real.exp (-Q y y)*C) := by
    funext y
    have zero := fresh_origin_measured ambient T basis probe cols s sub regular (q θ) (hq θ)
      b H ξ fs (p θ) (sameH θ) (sameξ θ) (read θ) a l y
    dsimp only at zero
    rw [same θ,damping_is_native] at zero
    exact congrArg (price * ·) zero
  change (∫ y : X,source (y,θ)) = _
  rw [eq,integral_const_mul,integral_mul_const]
  change price*(nativeGaussianMass Q*C) = price * N.primaryIntegrand z
    (N.complexColumnMark z v (T.rightMark (q θ) 0) (T.rightMark (q θ) 1) (nativeGaussianMass Q))
    (N.stress.symm (symmetricSquareProduct X (e₀ a) (e₀ l)))
  rw [N.complexColumnMark_slot]
  unfold C
  ring

#print axioms fresh_origin_measured
#print axioms fresh_origin_integral
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
