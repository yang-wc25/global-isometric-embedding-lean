import CriticalEmbedding.Convergence.PhysicalAppendedMixedBand
import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates
import CriticalEmbedding.NewBatch07.Sublevel.AffineDensity

/-! The two selected physical radii at the actual mixed determinant floor.
The angular sublevel invoice is kept explicit. -/
noncomputable section
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module MeasureTheory MeasureTheory.Measure
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GlobalEmbedding.Offline
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch07.Sublevel
open scoped MeasureTheory
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- The original probability interval. No endpoint convention is changed. -/
abbrev mixedRadialInterval : Set ℝ := Icc (-(1/2:ℝ)) (1/2:ℝ)
theorem mixedRadialInterval_mass : (volume : Measure ℝ) mixedRadialInterval = 1 := by
  norm_num [mixedRadialInterval,Real.volume_Icc]

/-- The two independent radii lie in the augmented first-purchase intervals.
The full degree of the determinant removes all tail variables from its top
coefficient, and the fastest wavelength factor cancels before taking powers. -/
theorem mixed_pair_remez {k n i j:ℕ} (Q:MvPolynomial (Fin (k+2)) ℝ)
    (degree:Q.totalDegree≤n) (top:j+i=n) (dim:0<n) {h η ρ a r κ gain:ℝ}
    (hp:0<h) (scale:0<ρ) (positive:0<a) (small:a≤r)
    (floor:0<κ) (nonneg:0≤gain)
    (coefficient:κ*ρ^n*h^(η/2)≤
      |((CriticalEmbedding.NewBatch07.Sublevel.partialEvalBivariate Q (RingHom.id ℝ)
        (0:Fin k→ℝ)).coeff j).coeff i|) (tail:Fin k→ℝ) :
    let α:=fun t:ℝ=>1+a*(t+1/2)
    let ν:Measure ℝ:=volume.restrict mixedRadialInterval
    let C:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
    let t:=gain*ρ^n*h^η
    (ν.prod ν) {z:ℝ×ℝ| |MvPolynomial.eval (Fin.cons (α z.2) (Fin.cons (α z.1) tail)) Q|≤t} ≤
      ENNReal.ofReal (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ)))) := by
  classical
  intro α ν C t
  let R:=1+r
  let u:=(((2*n:ℕ):ℝ)⁻¹)
  let mass:Measure (ℝ × ℝ):=(volume : Measure ℝ).prod (volume:Measure ℝ)
  let box:=mixedRadialInterval ×ˢ mixedRadialInterval
  let F:=fun z:ℝ×ℝ=>MvPolynomial.eval (Fin.cons z.2 (Fin.cons z.1 tail)) Q
  let event: Set (ℝ×ℝ):={z|z∈Icc (-R) R ×ˢ Icc (-R) R ∧ |F z|≤t}
  have rPos:0<R:=by dsimp [R];linarith
  have coeffPos:0<κ*ρ^n*h^(η/2):=mul_pos (mul_pos floor (pow_pos scale _)) (Real.rpow_pos_of_pos hp _)
  have tnn:0≤t:=mul_nonneg (mul_nonneg nonneg (pow_nonneg scale.le _)) (Real.rpow_nonneg hp.le _)
  have broad:=CriticalEmbedding.NewBatch07.Sublevel.volume_partialEvalBivariate_sublevel_le_uniform
    Q degree top dim rPos rPos coeffPos coefficient tail t tnn
  have cpos:0<C:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant_pos n rPos rPos
  have factor:(C/(κ*ρ^n*h^(η/2)))^u*t^u=(C*gain/κ)^u*h^(η/(4*(n:ℝ))):=by
    have split:h^η=h^(η/2)*h^(η/2):=by rw [←Real.rpow_add hp];congr 1;ring
    rw [←Real.mul_rpow (div_nonneg cpos.le coeffPos.le) tnn]
    have ratio:C/(κ*ρ^n*h^(η/2))*t=(C*gain/κ)*h^(η/2):=by
      dsimp only [t]
      rw [split]
      field_simp [floor.ne',(pow_pos scale n).ne',(Real.rpow_pos_of_pos hp (η/2)).ne']
      <;> ring
    rw [ratio,Real.mul_rpow (div_nonneg (mul_nonneg cpos.le nonneg) floor.le) (Real.rpow_nonneg hp.le _),
      ←Real.rpow_mul hp.le]
    congr 2
    dsimp [u]
    push_cast
    field_simp [(by exact_mod_cast dim.ne':(n:ℝ)≠0)]
    <;> ring
  have bound:mass event≤ENNReal.ofReal ((C*gain/κ)^u*h^(η/(4*(n:ℝ)))):=by
    change mass event≤_
    simpa only [←factor] using broad
  let shift:ℝ×ℝ:=(1+a/2,1+a/2)
  let move:=fun t:ℝ×ℝ=>shift+a • t
  have value(z:ℝ×ℝ):move z=(α z.1,α z.2):=by apply Prod.ext <;> change 1+a/2+a*_=1+a*(_+1/2) <;> ring
  have hF:Continuous F:=by
    let P:=CriticalEmbedding.NewBatch07.Sublevel.partialEvalBivariate Q (RingHom.id ℝ) tail
    exact (CriticalEmbedding.NewBatch07.Sublevel.continuous_bivariatePolynomialEval P).congr
      (fun z=>CriticalEmbedding.NewBatch07.Sublevel.eval_partialEvalBivariate Q (RingHom.id ℝ) tail z.1 z.2)
  have me:MeasurableSet event:=(measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_le hF.abs.measurable measurable_const)
  have moveMeas:Measurable move:=by dsimp [move];fun_prop
  have reg : (mass.restrict box).map move≤(ENNReal.ofReal (a⁻¹^2)) • mass:=by
    have price:=CriticalEmbedding.NewBatch07.Sublevel.map_restrict_withDensity_affine_le mass box
      (fun _=>1) (1:ℝ≥0) (by exact Filter.Eventually.of_forall (fun _=>by simp)) shift positive.ne'
    have dimension:Module.finrank ℝ (ℝ×ℝ)=2:=by simp
    simpa [move,dimension,abs_of_pos (inv_pos.mpr (pow_pos positive 2)),inv_pow] using price
  let smallSet:Set (ℝ×ℝ):={z| |F (move z)|≤t}
  have ms:MeasurableSet smallSet:=measurableSet_le (hF.abs.measurable.comp moveMeas) measurable_const
  have range (b:ℝ) (hb:b∈mixedRadialInterval):α b∈Icc (-R) R:=by
    have lower:=hb.1
    have upper:=hb.2
    change -(1/2:ℝ)≤b at lower
    change b≤(1/2:ℝ) at upper
    dsimp only [R,α]
    constructor <;> nlinarith only [small,positive,mul_le_mul_of_nonneg_left lower positive.le,
      mul_le_mul_of_nonneg_left upper positive.le]
  have same:smallSet∩box=(move ⁻¹' event)∩box:=by
    ext z
    constructor
    · intro hz
      exact ⟨⟨by rw [value];exact ⟨range _ hz.2.1,range _ hz.2.2⟩,hz.1⟩,hz.2⟩
    · intro hz
      exact ⟨hz.1.2,hz.2⟩
  have recast:{z:ℝ×ℝ| |MvPolynomial.eval (Fin.cons (α z.2) (Fin.cons (α z.1) tail)) Q|≤t}=smallSet:=by
    ext z; change _ ↔ |F (move z)|≤t; rw [value]; exact Iff.rfl
  change _≤_
  rw [recast,show ν.prod ν=mass.restrict box from Measure.prod_restrict _ _,
    Measure.restrict_apply ms,same,←Measure.restrict_apply (moveMeas me),←Measure.map_apply moveMeas me]
  calc
    _ ≤ ((ENNReal.ofReal (a⁻¹^2)) • mass) event := reg event
    _ ≤ ENNReal.ofReal (a⁻¹^2) * ENNReal.ofReal ((C*gain/κ)^u*h^(η/(4*(n:ℝ)))) :=
      mul_le_mul_right bound _
    _ = _ := by rw [←ENNReal.ofReal_mul (sq_nonneg _)];congr 1;ring


/-- Take the first letter among the fastest wavelengths. Only the second
letter pays a loss, twice, by the mixed bivariate coefficient. -/
theorem mixed_two_radius_cost {I V S:Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j:S ≃ₗ[ℝ] SymmetricSquare V) (β:I→StrongDual ℝ V) (rows:I→S)
    (two:2≤Fintype.card I) (u v shift:StrongDual ℝ V) (c₁ c₂:ℝ)
    {h η ρ a r κ gain:ℝ} (hp:0<h) (scale:0<ρ) (positive:0<a) (small:a≤r)
    (floor:0<κ) (nonneg:0≤gain) (first:1≤|c₁|) (second:ρ≤|c₂|) :
    let n:=Fintype.card I
    let p:=fun ξ=>(nativeRegisteredPencilMatrix j β rows ξ).det
    2*κ*h^(η/2)≤|(fderiv ℝ (fderiv ℝ p) u v) v| →
    let α:=fun t:ℝ=>1+a*(t+1/2)
    let law:Measure ℝ:=volume.restrict mixedRadialInterval
    let C:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
    (law.prod law) {z:ℝ×ℝ | |p (shift+(α z.1*c₁) • u+(α z.2*c₂) • v)| ≤ gain*ρ^2*h^η} ≤
      ENNReal.ofReal (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ)))) := by
  classical
  intro n p hessian α law C
  let mat:=nativeRegisteredPencilMatrix j β rows
  let Q:=nativeRadialDetPolynomial (c₁ • mat u) (c₂ • mat v) (mat shift)
  have nz:c₁≠0:=abs_pos.mp (one_pos.trans_le first)
  obtain ⟨degree,read,top⟩:=nativeRegisteredPencilMatrix_two_radii j β rows two u v shift c₁ c₂ nz
  have coeff:κ*ρ^2*h^(η/2)≤
      |((CriticalEmbedding.NewBatch07.Sublevel.partialEvalBivariate Q (RingHom.id ℝ)
        (0:Fin 1→ℝ)).coeff 2).coeff (n-2)| := by
    rw [top (0:Fin 1→ℝ),abs_mul,abs_mul,abs_div,abs_pow,abs_pow]
    rw [show |(2:ℝ)| = 2 by norm_num]
    have products:ρ^2≤|c₁| ^ (n-2)*|c₂| ^ 2:=by
      calc
        _ ≤ |c₂| ^ 2 := pow_le_pow_left₀ scale.le second _
        _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ first)
    have lower:κ*h^(η/2)≤|(fderiv ℝ (fderiv ℝ p) u v) v| / 2:=by linarith only [hessian]
    calc
      _ = ρ^2*(κ*h^(η/2)) := by ring
      _ ≤ _ := mul_le_mul products lower (mul_nonneg floor.le (Real.rpow_nonneg hp.le _))
        (mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _))
  have dim : 0 < n := by dsimp only [n]; omega
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast dim.ne'
  let root := (ρ^2)^((n:ℝ)⁻¹)
  have rootPos : 0 < root := Real.rpow_pos_of_pos (pow_pos scale _) _
  have rootPow : root^n = ρ^2 := by
    dsimp only [root]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg ρ), inv_mul_cancel₀ hn, Real.rpow_one]
  have test:=mixed_pair_remez (n:=n) (i:=n-2) (j:=2) Q degree
    (by omega) dim hp rootPos positive small floor nonneg
    (by rw [rootPow]; exact coeff) (fun _:Fin 1=>1)
  have eval (x y:ℝ):MvPolynomial.eval (Fin.cons y (Fin.cons x (fun _:Fin 1=>1))) Q=
      p (shift+(x*c₁) • u+(y*c₂) • v):=by
    have cmp : Fin.cons y (Fin.cons x (fun _ : Fin 1 => (1:ℝ))) = (![y,x,1] : Fin 3 → ℝ) := by
      funext a
      fin_cases a <;> rfl
    rw [cmp]
    exact read x y
  simpa only [eval,rootPow] using test

theorem mixed_two_angular_cost {X Y I V S:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j:S ≃ₗ[ℝ] SymmetricSquare V) (β:I→StrongDual ℝ V) (rows:I→S)
    (two:2≤Fintype.card I) (u:X→StrongDual ℝ V) (v:Y→StrongDual ℝ V)
    (shift:StrongDual ℝ V) (c₁ c₂:ℝ) {h η ρ a r κ gain:ℝ} (hp:0<h)
    (scale:0<ρ) (positive:0<a) (small:a≤r) (floor:0<κ) (nonneg:0≤gain)
    (first:1≤|c₁|) (second:ρ≤|c₂|) (angularPrice:ℝ≥0∞) :
    let n:=Fintype.card I
    let p:=fun ξ=>(nativeRegisteredPencilMatrix j β rows ξ).det
    let weak:Set (X×Y):={z | |(fderiv ℝ (fderiv ℝ p) (u z.1) (v z.2)) (v z.2)| < 2*κ*h^(η/2)}
    let α:=fun t:ℝ=>1+a*(t+1/2)
    let radial:Measure ℝ:=volume.restrict mixedRadialInterval
    let event:Set ((X×Y)×(ℝ×ℝ)):= {z | |p (shift + (α z.2.1*c₁) • u z.1.1 +
        (α z.2.2*c₂) • v z.1.2)| ≤ gain*ρ^2*h^η}
    let C:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
    MeasurableSet weak→MeasurableSet event→(∀ᵐ x ∂μ,ν (Prod.mk x ⁻¹' weak)≤angularPrice) →
    ((μ.prod ν).prod (radial.prod radial)) event ≤ μ univ*angularPrice+
      ((μ univ)*(ν univ))*ENNReal.ofReal
        (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ)))) := by
  classical
  intro n p weak α radial event C weakMeas eventMeas irregular
  letI : IsProbabilityMeasure radial:=⟨by
    change volume.restrict mixedRadialInterval univ=1
    rw [Measure.restrict_apply_univ,mixedRadialInterval_mass]⟩
  let spectral:=ENNReal.ofReal (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ))))
  let firstEvent:=weak ×ˢ (univ:Set (ℝ×ℝ))
  let secondEvent:=event∩(Prod.fst ⁻¹' weak)ᶜ
  have cover:event⊆firstEvent∪secondEvent:=by
    intro z hz
    by_cases thin:z.1∈weak
    · exact Or.inl ⟨thin,Set.mem_univ _⟩
    · exact Or.inr ⟨hz,thin⟩
  have one:((μ.prod ν).prod (radial.prod radial)) firstEvent ≤ μ univ*angularPrice:=by
    dsimp only [firstEvent]
    rw [Measure.prod_prod,measure_univ,mul_one,Measure.prod_apply weakMeas]
    calc
      _ ≤ ∫⁻ _x,angularPrice ∂μ := lintegral_mono_ae irregular
      _ = _ := by simp [mul_comm]
  have twoPrice:((μ.prod ν).prod (radial.prod radial)) secondEvent ≤ ((μ univ)*(ν univ))*spectral:=by
    rw [Measure.prod_apply (eventMeas.inter (measurable_fst weakMeas).compl)]
    calc
      _ ≤ ∫⁻ _z,spectral ∂(μ.prod ν) := by
        apply lintegral_mono
        intro z
        by_cases thin:z∈weak
        · have none:Prod.mk z ⁻¹' secondEvent=∅:=by
            apply Set.eq_empty_iff_forall_notMem.mpr
            exact fun _ hz=>hz.2 thin
          change (radial.prod radial) (Prod.mk z ⁻¹' secondEvent) ≤ spectral
          rw [none,measure_empty]
          exact bot_le
        · have hessian:2*κ*h^(η/2)≤|(fderiv ℝ (fderiv ℝ p) (u z.1) (v z.2)) (v z.2)|:=le_of_not_gt thin
          have sub:Prod.mk z ⁻¹' secondEvent⊆Prod.mk z ⁻¹' event:=fun _ hz=>hz.1
          exact (measure_mono sub).trans
            (mixed_two_radius_cost j β rows two (u z.1) (v z.2) shift c₁ c₂ hp
              scale positive small floor nonneg first second hessian)
      _ = _ := by simp [Measure.prod_apply, mul_comm]
  exact (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add one twoPrice))

#print axioms mixed_pair_remez
#print axioms mixed_two_radius_cost
#print axioms mixed_two_angular_cost

section Consumer
open CriticalEmbedding.Convergence.FreshRegister

/-- Actual kernel coordinates in the material-center matrix; hence
a determinant exception in this statement is a genuine receiver event. -/
theorem mixed_center_pencil {J S F : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n q : ℕ}
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
    (B : S →L[ℝ] CriticalEmbedding.E q) (frame : B.ker ≃ₗᵢ[ℝ] F)
    (ξ : StrongDual ℝ (CriticalEmbedding.E n)) :
    materialGridCenterMatrix tensor dual basis B frame ξ = nativeRegisteredPencilMatrix tensor
      dual (fun i => (frame.symm (basis i):S)) ξ := by
  have re : Complex.reCLM.comp (Complex.ofRealCLM.comp ξ) = ξ := by ext v; rfl
  ext i l
  simp only [materialGridCenterMatrix,nativeRegisteredPencilMatrix,re,coordinatePencilOperator_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] <;> rfl
#print axioms mixed_center_pencil

/-- Pay the two actual radial coordinates at scale R h^β.  The
angular invoice is separate: no pointwise Hessian lower bound is
silently assumed on the product of the two independent draws. -/
theorem mixed_center_pair {X Y J S F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n q stage : ℕ}
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
    (B : S →L[ℝ] CriticalEmbedding.E q) (frame : B.ker ≃ₗᵢ[ℝ] F)
    (two : 2 ≤ Fintype.card J)
    (u : X → StrongDual ℝ (CriticalEmbedding.E n)) (v : Y → StrongDual ℝ (CriticalEmbedding.E n))
    (shift : StrongDual ℝ (CriticalEmbedding.E n)) (c₁ c₂ : ℝ)
    (par : PhysicalFeedbackParameters n stage)
    {h R κ gain : ℝ} (pos : 0 < h) (small : h ≤ 1)
    (radius : 0 < R) (floor : 0 < κ) (nn : 0 ≤ gain)
    (first : 1 ≤ |c₁|) (second : h^(2*fourthExitSlope stage) ≤ |c₂|)
    (angular : ℝ≥0∞) :
    let m := Fintype.card J
    let p := fun ξ => (materialGridCenterMatrix tensor dual basis B frame ξ).det
    let weak : Set (X×Y) := {z | |(fderiv ℝ (fderiv ℝ p) (u z.1) (v z.2)) (v z.2)| <
      2*κ*h^(par.η/2)}
    let α := fun t : ℝ => 1+R*h^par.β*(t+1/2)
    let radial : Measure ℝ := volume.restrict mixedRadialInterval
    let event : Set ((X×Y)×(ℝ×ℝ)) := {z | |p (shift + (α z.2.1*c₁) • u z.1.1 +
      (α z.2.2*c₂) • v z.1.2)| ≤ gain*h^(par.η+4*fourthExitSlope stage)}
    let C := bivariateCoefficientLengthConstant m (1+R) (1+R)
    MeasurableSet weak → MeasurableSet event →
    (∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' weak) ≤ angular) →
    ((μ.prod ν).prod (radial.prod radial)) event ≤ μ univ*angular+
      ((μ univ)*(ν univ))*ENNReal.ofReal
        (R⁻¹^2*(C*gain/κ)^(((2*m:ℕ):ℝ)⁻¹)*h^(par.η/(4*(m:ℝ))-2*par.β)) := by
  intro m p weak α radial event C hweak hEvent paid
  let rows := fun i => (frame.symm (basis i):S)
  have reading : p = fun ξ => (nativeRegisteredPencilMatrix tensor dual rows ξ).det := by
    funext ξ
    exact congrArg Matrix.det (mixed_center_pencil tensor dual basis B frame ξ)
  have rate : 0 < R*h^par.β := mul_pos radius (Real.rpow_pos_of_pos pos _)
  have top : R*h^par.β ≤ R := mul_le_of_le_one_right radius.le
    (Real.rpow_le_one pos.le small par.beta_pos.le)
  have bad : event = {z : (X×Y)×(ℝ×ℝ) |
      |p (shift+(α z.2.1*c₁) • u z.1.1+(α z.2.2*c₂) • v z.1.2)| ≤
      gain*(h^(2*fourthExitSlope stage))^2*h^par.η} := by
    have equal : gain*(h^(2*fourthExitSlope stage))^2*h^par.η =
        gain*h^(par.η+4*fourthExitSlope stage) := by
      rw [mul_assoc,←Real.rpow_mul_natCast pos.le,←Real.rpow_add pos]
      congr 2
      push_cast
      ring
    dsimp only [event]
    rw [equal]
  have invoice : R⁻¹^2*(C*gain/κ)^(((2*m:ℕ):ℝ)⁻¹)*h^(par.η/(4*(m:ℝ))-2*par.β) =
      (R*h^par.β)⁻¹^2*(C*gain/κ)^(((2*m:ℕ):ℝ)⁻¹)*h^(par.η/(4*(m:ℝ))) := by
    rw [Real.rpow_sub pos,show 2*par.β = par.β*(2:ℕ) by push_cast; ring,
      Real.rpow_mul_natCast pos.le]
    simp only [_root_.mul_inv_rev, mul_pow, ← inv_pow, div_eq_mul_inv]
    ring
  rw [bad] at hEvent ⊢
  dsimp only [weak] at hweak paid
  rw [reading] at hweak paid hEvent ⊢
  rw [invoice]
  exact mixed_two_angular_cost μ ν tensor dual rows two u v shift c₁ c₂ pos
    (Real.rpow_pos_of_pos pos _) rate top floor nn first second angular hweak hEvent paid
#print axioms mixed_center_pair

/-- The choices are made in the occupied word.  All the untouched
angular variables remain as the literal sum over the other addresses;
the two marked slots are distinct.  A common deterministic tail must
be frozen before the two radii are drawn. -/
theorem mixed_registered_row_event {U V J S F : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n q stage : ℕ}
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
    (B : S →L[ℝ] CriticalEmbedding.E q) (frame : B.ker ≃ₗᵢ[ℝ] F)
    (two : 2 ≤ Fintype.card J)
    (par : PhysicalFeedbackParameters n stage)
    {h R κ gain : ℝ} (pos : 0 < h) (small : h ≤ 1)
    (radius : 0 < R) (floor : 0 < κ) (nn : 0 ≤ gain)
    {Address : Type*} [DecidableEq Address] (m : Address →₀ ℤ) (wave : Address → ℝ)
    (several : 1 < m.support.card)
    (band : ∀ l ∈ m.support,
      h^(blockExponent stage+2*fourthExitSlope stage) ≤ wave l ∧ wave l ≤ h^(blockExponent stage))
    (size : (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4) :
    ∃ i ∈ m.support, ∃ j ∈ m.support, i ≠ j ∧ (∀ l ∈ m.support, wave i ≤ wave l) ∧
    ∀ (u : U → StrongDual ℝ (CriticalEmbedding.E n)) (v : V → StrongDual ℝ (CriticalEmbedding.E n))
      (fixed : Address → StrongDual ℝ (CriticalEmbedding.E n)) (angular : ℝ≥0∞),
    let coeff := fun l => (m l:ℝ)*(wave i/wave l)
    let p := fun ξ => (materialGridCenterMatrix tensor dual basis B frame ξ).det
    let weak : Set (U×V) := {z | |(fderiv ℝ (fderiv ℝ p) (u z.1) (v z.2)) (v z.2)| <
      2*κ*h^(par.η/2)}
    let α := fun t : ℝ => 1+R*h^par.β*(t+1/2)
    let radial : Measure ℝ := volume.restrict mixedRadialInterval
    let read := fun (z : (U×V)×(ℝ×ℝ)) (k : Address) =>
      if k = i then (α z.2.1*coeff i) • u z.1.1 else
        if k = j then (α z.2.2*coeff j) • v z.1.2 else coeff k • fixed k
    let event : Set ((U×V)×(ℝ×ℝ)) := {z |
      |p (∑ k ∈ m.support, read z k)| ≤ gain*h^(par.η+4*fourthExitSlope stage)}
    let dim := Fintype.card J
    let C := bivariateCoefficientLengthConstant dim (1+R) (1+R)
    MeasurableSet weak → MeasurableSet event →
    (∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' weak) ≤ angular) →
    ((μ.prod ν).prod (radial.prod radial)) event ≤ μ univ*angular+
      ((μ univ)*(ν univ))*ENNReal.ofReal
        (R⁻¹^2*(C*gain/κ)^(((2*dim:ℕ):ℝ)⁻¹)*h^(par.η/(4*(dim:ℝ))-2*par.β)) := by
  obtain ⟨i,hi,j,hj,diff,price⟩ := fourth_site_fastest_pair (e:=blockExponent stage)
    (γ:=fourthExitSlope stage) m wave pos several band size
  refine ⟨i,hi,j,hj,diff,fun l hl => (price.2 l hl).1,?_⟩
  intro u v fixed angular coeff p weak α radial read event dim C hw he paid
  let rest := (m.support.erase i).erase j
  let tail := ∑ l ∈ rest, coeff l • fixed l
  have eval (z : (U×V)×(ℝ×ℝ)) : (∑ k ∈ m.support, read z k) =
      tail + (α z.2.1*coeff i) • u z.1.1 + (α z.2.2*coeff j) • v z.1.2 := by
    have other : j ∈ m.support.erase i := Finset.mem_erase.mpr ⟨diff.symm,hj⟩
    have restEval : (∑ k ∈ rest, read z k) = tail := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      have out := Finset.mem_erase.mp hk
      simp only [read, if_neg out.1, if_neg (Finset.mem_erase.mp out.2).1]
    rw [←Finset.add_sum_erase _ _ hi,←Finset.add_sum_erase _ _ other]
    change read z i + (read z j + (∑ k ∈ rest, read z k)) = _
    rw [restEval]
    simp only [read, if_true, if_neg diff.symm]
    abel
  have formula : event = {z : (U×V)×(ℝ×ℝ) |
      |p (tail + (α z.2.1*coeff i) • u z.1.1 + (α z.2.2*coeff j) • v z.1.2)| ≤
        gain*h^(par.η+4*fourthExitSlope stage)} := by
    ext z
    simp only [event,mem_setOf_eq,eval]
  rw [formula] at he ⊢
  exact mixed_center_pair μ ν tensor dual basis B frame two u v tail (coeff i) (coeff j)
    par pos small radius floor nn price.1 (price.2 j hj).2.1 angular hw he paid
#print axioms mixed_registered_row_event

/-- The real radial reserve after paying the original scale twice.
No estimate on the angular invoice is included in this inequality. -/
theorem mixed_radial_reserve (n stage : ℕ) (np : 0 < n) (K : ℝ) (hk : 0 ≤ K) :
    let par := physicalSamplingParameters n stage K hk
    (30+32*K)*par.β ≤ par.η/(4*(n:ℝ)) - 2*par.β := by
  intro par
  have npos : (0:ℝ) < n := by exact_mod_cast np
  have pos : 0 < feedbackSamplingDenominator n K := by
    unfold feedbackSamplingDenominator
    positivity
  have eq : feedbackSamplingDenominator n K*par.β = par.η := by
    exact mul_div_cancel₀ _ pos.ne'
  have adjust : (32+32*K)*(4*(n:ℝ)) ≤ feedbackSamplingDenominator n K := by
    unfold feedbackSamplingDenominator
    nlinarith only [hk]
  rw [le_sub_iff_add_le,le_div_iff₀ (by positivity : (0:ℝ)<4*n)]
  exact (show ((30+32*K)*par.β + 2*par.β)*(4*(n:ℝ)) =
    ((32+32*K)*(4*(n:ℝ)))*par.β by ring).trans_le
      ((mul_le_mul_of_nonneg_right adjust par.beta_pos.le).trans_eq eq)
#print axioms mixed_radial_reserve
end Consumer
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
