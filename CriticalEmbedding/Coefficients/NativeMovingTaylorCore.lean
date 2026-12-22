import CriticalEmbedding.Coefficients.NativeReachedGaussianTables
import CriticalEmbedding.Convergence.PhysicalSamplingParameterChoice
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Nat.Choose.Sum

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance mtcFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ))
    (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section MovingCenterTaylor

open _root_.CriticalEmbedding.Endpoint GaussianPrimary CriticalEmbedding.Convergence

private def smoothParameterFunctions : Submodule ℝ ((ℝ × ℝ) → ℝ) where
  carrier := {g | ContDiff ℝ ∞ g}
  zero_mem' := show ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℝ)) from contDiff_const
  add_mem' := fun {a b} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) => ha.add hb
  smul_mem' := fun c {a} (ha : ContDiff ℝ ∞ a) => ha.const_smul c

private theorem smoothParameterFunctions_contDiff (f : smoothParameterFunctions) :
    ContDiff ℝ ∞ f.val := f.property

private def parameterDerivation (v : ℝ × ℝ) : Module.End ℝ smoothParameterFunctions where
  toFun f := ⟨fun p => fderiv ℝ f.val p v,
    ((smoothParameterFunctions_contDiff f).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    apply Subtype.ext
    funext p
    change (fderiv ℝ (f.val+g.val) p) v = fderiv ℝ f.val p v + fderiv ℝ g.val p v
    rw [fderiv_add ((smoothParameterFunctions_contDiff f).differentiable (by simp) p)
      ((smoothParameterFunctions_contDiff g).differentiable (by simp) p)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (c • f.val) p v = c • fderiv ℝ f.val p v
    rw [fderiv_const_smul ((smoothParameterFunctions_contDiff f).differentiable (by simp) p) c]
    rfl

private theorem parameterDerivation_add (v w : ℝ × ℝ) :
    parameterDerivation (v+w) = parameterDerivation v+parameterDerivation w := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext p
  change fderiv ℝ f.val p (v + w) = fderiv ℝ f.val p v + fderiv ℝ f.val p w
  exact map_add (fderiv ℝ f.val p) v w

private theorem parameterDerivation_commute (v w : ℝ × ℝ) :
    Commute (parameterDerivation v) (parameterDerivation w) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext p
  have smooth : ContDiff ℝ ∞ (fderiv ℝ f.val) :=
    (smoothParameterFunctions_contDiff f).fderiv_right (by simp)
  have second (a b : ℝ × ℝ) :
      fderiv ℝ (fun t => fderiv ℝ f.val t b) p a = fderiv ℝ (fderiv ℝ f.val) p a b := by
    simp only [fderiv_clm_apply (smooth.differentiable (by simp) p)
      (differentiableAt_const (c:=b)),fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.comp_zero,
      zero_add,ContinuousLinearMap.flip_apply]
  change fderiv ℝ (fun t => fderiv ℝ f.val t w) p v =
    fderiv ℝ (fun t => fderiv ℝ f.val t v) p w
  rw [second,second]
  exact ((smoothParameterFunctions_contDiff f).contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

private theorem parameterDerivation_line (v : ℝ × ℝ) (f : smoothParameterFunctions)
    (base : ℝ × ℝ) (j : ℕ) (s : ℝ) :
    ((parameterDerivation v ^ j) f).val (base+s • v) =
      iteratedDeriv j (fun t : ℝ => f.val (base+t • v)) s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    let h := ((parameterDerivation v ^ j) f)
    have eq : (fun t : ℝ => h.val (base+t • v)) =
        iteratedDeriv j (fun t : ℝ => f.val (base+t • v)) := funext ih
    rw [pow_succ',Module.End.mul_apply,iteratedDeriv_succ,←eq]
    exact (((smoothParameterFunctions_contDiff h).differentiable (by simp) _).deriv_comp_add_smul
      (x:=base) (t:=s) (y:=v)).symm

/-- The moving-center derivative contains every width/center split.
The two differentiations commute on the actual two-parameter function.
Their binomial multiplicities cancel the factorial of the joint order. -/
theorem movingCenterTaylor_coefficient (g : ℝ × ℝ → ℝ) (reg : ContDiff ℝ ∞ g) (k : ℕ) :
    (k.factorial:ℝ)⁻¹ * iteratedDeriv k (fun d : ℝ => g (d,d)) 0 =
      ∑ j : Fin (k+1), ((k-j.val).factorial:ℝ)⁻¹ *
        iteratedDeriv (k-j.val) (fun t : ℝ =>
          (j.val.factorial:ℝ)⁻¹ * iteratedDeriv j.val (fun s : ℝ => g (s,t)) 0) 0 := by
  classical
  let f : smoothParameterFunctions := ⟨g,reg⟩
  let a : ℝ × ℝ := (1,0)
  let b : ℝ × ℝ := (0,1)
  let A := parameterDerivation a
  let B := parameterDerivation b
  let read : Module.End ℝ smoothParameterFunctions →ₗ[ℝ] ℝ :=
    { toFun := fun U => (U f).val (0,0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have commute : Commute A B := parameterDerivation_commute _ _
  have diag : read ((A+B)^k) = iteratedDeriv k (fun t : ℝ => g (t,t)) 0 := by
    change (((parameterDerivation a+parameterDerivation b)^k) f).val (0,0)=_
    rw [←parameterDerivation_add]
    simpa [a,b,f,Prod.smul_mk] using parameterDerivation_line (a+b) f (0,0) k 0
  have split (j r : ℕ) :
      read (A^j*B^r) = iteratedDeriv r (fun t : ℝ =>
        iteratedDeriv j (fun s : ℝ => g (s,t)) 0) 0 := by
    rw [(commute.pow_pow j r).eq]
    have width (t : ℝ) : ((A^j) f).val (0,t) = iteratedDeriv j (fun s : ℝ => g (s,t)) 0 := by
      simpa [A,a,f,Prod.smul_mk] using parameterDerivation_line a f (0,t) j 0
    have center := parameterDerivation_line b ((A^j) f) (0,0) r 0
    change ((B ^ r) ((A ^ j) f)).val (0,0) = _
    simpa [B,b,Prod.smul_mk,width] using center
  have count := congrArg read (commute.add_pow' k)
  rw [map_sum] at count
  simp_rw [map_nsmul, nsmul_eq_mul,split] at count
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (k.choose i : ℝ) * iteratedDeriv j (fun t => iteratedDeriv i (fun s => g (s, t)) 0) 0)] at count
  rw [←diag,count,Finset.mul_sum,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have le : j.val≤k := by omega
  have choice : (k.choose j.val:ℝ)*(j.val.factorial:ℝ)*((k-j.val).factorial:ℝ)=(k.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  have fac : (k.factorial:ℝ)⁻¹*(k.choose j.val:ℝ)=
      ((k-j.val).factorial:ℝ)⁻¹*(j.val.factorial:ℝ)⁻¹ := by
    field_simp
    nlinarith only [choice]
  rw [iteratedDeriv_const_mul_field]
  change (k.factorial:ℝ)⁻¹*((k.choose j.val:ℝ)*_) = ((k-j.val).factorial:ℝ)⁻¹*((j.val.factorial:ℝ)⁻¹*_)
  rw [←mul_assoc,fac,mul_assoc]


/-- Reading the signed spatial moment along its defining straight line
uses the original offset twice, in the fixed last slot and in the
direction of the center translation. -/
private theorem signedSpatialMoment_line (h : Model × Model → ℝ) (smooth : ContDiff ℝ ∞ h)
    (r : ℕ) (z y : Model) :
    signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) r h (z,y) =
      (r.factorial:ℝ)⁻¹ * iteratedDeriv r (fun t : ℝ => h (z-t•y,y)) 0 := by
  let base : Model × Model := (z,y)
  let v : Model × Model := (-y,0)
  let line := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have translated (t : ℝ) : base+line t=(z-t•y,y) := by
    simp [base,line,v,Prod.smul_mk,sub_eq_add_neg]
  have jets:=material_affine_slice_jet h smooth base line 0 r
  simp only [translated] at jets
  rw [iteratedDeriv_eq_iteratedFDeriv,jets]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,line,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul,zero_smul,sub_zero]
  rfl

/-- At a fixed native offset and an original material parameter, the
Taylor coefficient along the actual moving center is the complete sum
of the material width coefficients and signed center moments. -/
theorem moving_native_coefficient {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : (Z × (ℝ × Model)) × Model → ℝ) (sf : ContDiff ℝ ∞ F)
    (θ : Z) (z y : Model) (k : ℕ) :
    (k.factorial:ℝ)⁻¹ * iteratedDeriv k (fun d : ℝ => F ((θ,(d,z-d•y)),y)) 0 =
      ∑ j : Fin (k+1), signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) (k-j.val)
        (fun p : Model × Model => materialWidthCoefficient j.val F ((θ,p.1),p.2)) (z,y) := by
  let g := fun w : ℝ × ℝ => F ((θ,(w.1,z-w.2•y)),y)
  have smooth : ContDiff ℝ ∞ g := sf.comp (by fun_prop)
  rw [movingCenterTaylor_coefficient g smooth k]
  apply Finset.sum_congr rfl
  intro j _
  have sub : ContDiff ℝ ∞ (fun p : Model × Model => materialWidthCoefficient j.val F ((θ,p.1),p.2)) :=
    (materialWidthCoefficient_smooth _ F sf).comp (by fun_prop)
  rw [signedSpatialMoment_line _ sub]
  congr 2
  funext t
  simpa only [smul_eq_mul,g] using
    (materialWidthCoefficient_apply j.val F sf θ (z-t•y) y).symm

/-- This is the coefficient of the physical Gaussian mass or of its
offset derivative, in the same velocity direction used in the mixed
term. The statement applies to each original quadrature angle. -/
theorem positionMassRead_moving_coefficient {Z J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [Fintype J] (A : GrowingPrimaryMenu J (Z × (ℝ × Model)) n)
    (flat : ∀ y:Model, ‖y‖<1 → A.cutoff y=1) (test : Fin n) (dir : Option Model)
    (θ : Z) (z y : Model) (k : ℕ) :
    (k.factorial:ℝ)⁻¹ * iteratedDeriv k (fun d : ℝ => positionMassRead A dir ((θ,(d,z-d•y)),y)) 0 =
      ∑ j : Fin (k+1), signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) (k-j.val)
        (fun p : Model × Model => materialWidthCoefficient j.val (positionMassRead A dir) ((θ,p.1),p.2)) (z,y) :=
  moving_native_coefficient (positionMassRead A dir) (positionMassRead_price A flat test dir 0).1 θ z y k


end MovingCenterTaylor

section OriginalAngularTaylor

open _root_.CriticalEmbedding.Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory

variable {Ω θSpace : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
  [MetricSpace θSpace] [MeasurableSpace θSpace] [BorelSpace θSpace] [CompactSpace θSpace]

theorem compactAngle_deriv {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (μ : Measure θSpace) [IsFiniteMeasure μ]
    (key : θSpace → Ω) (ck : Continuous key) (f : Ω × ℝ → B) (sf : ContDiff ℝ ∞ f)
    (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun t => ∫ θ, f (key θ,t) ∂μ) x =
      ∫ θ, iteratedDeriv j (fun t : ℝ => f (key θ,t)) x ∂μ := by
  let L := ContinuousLinearMap.inr ℝ Ω ℝ
  have slice (p : Ω) (u : ℝ) (k : ℕ) :
      iteratedFDeriv ℝ k (fun t : ℝ => f (p,t)) u =
        (iteratedFDeriv ℝ k f (p,u)).compContinuousLinearMap (fun _ => L) := by
    have same (t : ℝ) : (p,(0:ℝ))+L t=(p,t) := by simp [L]
    simpa only [same] using material_affine_slice_jet f sf (p,0) L u k
  let obs : NativeMeanObservation θSpace ℝ B j :=
    { domain:=univ
      openDomain:=isOpen_univ
      window:=∅
      compact:=isCompact_empty
      inside:=empty_subset _
      field θ t:=f (key θ,t)
      regular θ:=(sf.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      joint k _:=by
        let pull : ContinuousMultilinearMap ℝ (fun _ : Fin k => Ω × ℝ) B →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) B :=
          ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => L)
        have reg := (sf.iteratedFDeriv_right (m:=∞) (i:=k) (by simp)).continuous
        have c : Continuous (fun w : ℝ × θSpace => (key w.2,w.1)) :=
          (ck.comp continuous_snd).prodMk continuous_fst
        exact (pull.continuous.comp (reg.comp c)).continuousOn.congr (fun t _=>slice _ _ _) }
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j=>ℝ) B (fun _=>1)
  have jet := obs.mean_jet μ j (by omega) (Set.mem_univ x)
  have hi := obs.jet_integrable μ j (by omega) (Set.mem_univ x)
  simp_rw [iteratedDeriv_eq_iteratedFDeriv]
  change ev (iteratedFDeriv ℝ j (obs.mean μ) x) = ∫ θ,ev (obs.jet j x θ) ∂μ
  rw [jet]
  exact (ev.integral_comp_comm hi).symm

/-- The mixed Taylor formula survives averaging with the original angle
law. All derivatives still act at the actual translated center before
the spatial Gaussian is integrated. -/
theorem angular_moving_native_coefficient (μ : Measure θSpace) [IsFiniteMeasure μ]
    (key : θSpace → Ω) (ck : Continuous key)
    (F : (Ω × (ℝ × Model)) × Model → ℝ) (sf : ContDiff ℝ ∞ F)
    (z y : Model) (k : ℕ) :
    (k.factorial:ℝ)⁻¹ * iteratedDeriv k
      (fun d : ℝ => ∫ θ,F ((key θ,(d,z-d•y)),y) ∂μ) 0 =
      ∑ j : Fin (k+1), signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) (k-j.val)
        (angularIntegral μ key (materialWidthCoefficient j.val F)) (z,y) := by
  let g := fun w : ℝ × ℝ => angularIntegral μ key F ((w.1,z-w.2•y),y)
  have sd : ContDiff ℝ ∞ g :=
    (angularIntegral_smooth μ key ck F sf).comp (by fun_prop)
  change (k.factorial:ℝ)⁻¹ * iteratedDeriv k (fun d : ℝ=>g (d,d)) 0=_
  rw [movingCenterTaylor_coefficient g sd k]
  apply Finset.sum_congr rfl
  intro j _
  let V:=materialWidthCoefficient j.val F
  have smooth := angularIntegral_smooth μ key ck V (materialWidthCoefficient_smooth j.val F sf)
  rw [signedSpatialMoment_line _ smooth]
  have field : (fun t : ℝ => (j.val.factorial:ℝ)⁻¹ *
      iteratedDeriv j.val (fun d:ℝ=>g (d,t)) 0) =
      fun t : ℝ => angularIntegral μ key V (z-t•y,y) := by
    funext t
    let a := fun p : Ω × ℝ => F ((p.1,(p.2,z-t•y)),y)
    have ha : ContDiff ℝ ∞ a := sf.comp (by fun_prop)
    change (j.val.factorial:ℝ)⁻¹ * iteratedDeriv j.val (fun d:ℝ=>∫ θ,a (key θ,d) ∂μ) 0 =
      ∫ θ,V ((key θ,z-t•y),y) ∂μ
    rw [compactAngle_deriv μ key ck a ha,← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall (fun θ=>by simpa only [V,a,smul_eq_mul] using
      (materialWidthCoefficient_apply j.val F sf (key θ) (z-t•y) y).symm)
  rw [field]

end OriginalAngularTaylor


section OriginalIntegratedTaylor

open _root_.CriticalEmbedding.Endpoint GaussianPrimary CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing MeasureTheory
open scoped NNReal ENNReal

variable {Ω J : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {Kθ : Set Ω} [Fintype J]

private theorem integrated_moving_coefficient (μ : Measure ↥Kθ) [IsFiniteMeasure μ]
    (compactAngle : IsCompact Kθ) (A : GrowingPrimaryMenu J (Ω × (ℝ × Model)) n)
    (flat : ∀ y:Model,‖y‖<1→A.cutoff y=1) (test:Fin n) (dir:Option Model)
    (k:ℕ) (O:Set Model) (op:IsOpen O)
    (admitted:∀θ:Kθ,∀x∈O,(θ.val,((0:ℝ),x))∈A.parameters) (z:Model) (hz:z∈O) :
    (∫ y:Model,(k.factorial:ℝ)⁻¹ * iteratedDeriv k
      (fun d:ℝ=>∫ θ:Kθ,positionMassRead A dir ((θ.val,(d,z-d•y)),y) ∂μ) 0) =
      ∑ j:Fin (k+1),sampledPositionMoment μ A dir j.val (k-j.val) z := by
  classical
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp compactAngle
  let U:=positionMassRead A dir
  have smooth : ContDiff ℝ ∞ U := (positionMassRead_price A flat test dir 0).1
  let term := fun (j:Fin (k+1)) (y:Model) =>
    signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) (k-j.val)
       (angularIntegral μ ((↑):Kθ→Ω) (materialWidthCoefficient j.val U)) (z,y)
  have existsIntegral (j:Fin (k+1)) : Integrable (term j) := by
    obtain ⟨row⟩ := sampledPositionMoment_rows μ compactAngle A flat test dir j.val
      (k-j.val) O op admitted 0
    exact row.value_integrable hz
  calc
    _ = ∫ y:Model,∑ j:Fin (k+1),term j y := by
      apply integral_congr_ae
      exact .of_forall (fun y=>angular_moving_native_coefficient μ ((↑):Kθ→Ω)
        continuous_subtype_val U smooth z y k)
    _ = ∑ j:Fin (k+1),∫ y:Model,term j y := integral_finsetSum _ (fun j _=>existsIntegral j)
    _ = _ := rfl

variable {L I : Type*} [Fintype L] [Fintype I]
  {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {index:L}
  {S:Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h:ℕ}
  {F:M→CriticalEmbedding.E (criticalDim n)} {σ:ℝ} {N:NormalMeanChart S h F (site.chart index) σ}
  {A:(z:N.domain)→PhysicalMeanCover N z.val z.property Kθ}
  (G:SpatialGaussianFamily (site:=site) (i:=index) A I) {t:MeanIntensityField A}

/-- The original parameter, signed density, and moving center are
retained before averaging. There is no spatial center change in the
outer integration variable. -/
def originalMovingPositionRead (a:I) (c:G.Coefficients a t) (dir:Option Model)
    (θ:Kθ) (d:ℝ) (z y:Model) : ℝ :=
  positionMassRead (originalPositionMenu G a c) dir ((θ.val,(d,z-d•y)),y)

/-- Each term used by the global residual recursion is the integrated
Taylor coefficient of its original angle-averaged position mass or
mixed velocity. The center is translated before differentiation, and
the integral of every summand in the finite expansion exists. -/
theorem nativePositionCoefficient_moving_read (coeff:∀a,G.Coefficients a t) (dir:Option Model)
    (k:ℕ) (test:Fin n) (thick:∀a,closure N.domain⊆interior (coeff a).compactCenters)
    (z:N.domain) :
    nativePositionCoefficient G coeff dir k z.val =
      ∑ a,∫ y:Model,(k.factorial:ℝ)⁻¹ * iteratedDeriv k (fun d:ℝ =>
        ∫ θ:Kθ,originalMovingPositionRead G a (coeff a) dir θ d z.val y ∂G.law₀) 0 := by
  classical
  letI := G.law₀_finite
  apply Finset.sum_congr rfl
  intro a _
  apply Eq.symm
  apply integrated_moving_coefficient G.law₀ G.compactAngle (originalPositionMenu G a (coeff a))
    (G.menu a).plateau test dir k (interior (coeff a).compactCenters) isOpen_interior _
    z.val (thick a (subset_closure z.property))
  intro θ u hu
  exact ⟨θ.property,by simp,interior_subset hu⟩

end OriginalIntegratedTaylor

section JointMaterialPrimary

open _root_.CriticalEmbedding.Endpoint GaussianPrimary CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open GlobalEmbedding.Offline IsManifold MeasureTheory

local notation "PhysicalTarget" => CriticalEmbedding.E (criticalDim n)

variable {P Θ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace Θ]

/-- The angle is held fixed only in the spatial derivative. Its value
remains a continuous parameter of the entire multilinear derivative. -/
private theorem joint_spatial_derivative {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (H : P × X → Y) (O : Set X) (op : IsOpen O)
    (smooth : ContDiffOn ℝ ∞ H (univ ×ˢ O)) (key : Θ→P) (ck : Continuous key) (k:ℕ) :
    ContinuousOn (fun q:X×Θ=>iteratedFDeriv ℝ k (fun z:X=>H (key q.2,z)) q.1) (O ×ˢ univ) := by
  let U : Set (P×X):=univ ×ˢ O
  have ou : IsOpen U:=isOpen_univ.prod op
  let L:=ContinuousLinearMap.inr ℝ P X
  let pull : ContinuousMultilinearMap ℝ (fun _ : Fin k => P × X) Y →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => L)
  have cont : ContinuousOn (iteratedFDeriv ℝ k H) U :=
    (smooth.continuousOn_iteratedFDerivWithin (m:=k) (by simp) ou.uniqueDiffOn).congr
      (fun x hx=>(iteratedFDerivWithin_of_isOpen k ou hx).symm)
  have slice (p:P) (z:X) (hz:z∈O) :
      iteratedFDeriv ℝ k (fun a:X=>H (p,a)) z =
        pull (iteratedFDeriv ℝ k H (p,z)) := by
    let trans:=fun q:P×X=>(p,(0:X))+q
    have tr : ContDiffOn ℝ ∞ trans U := (contDiff_const.add contDiff_id).contDiffOn
    have reg : ContDiffOn ℝ ∞ (H ∘ trans) U := smooth.comp tr (fun q hq=>by simpa [trans,U] using hq)
    have zL : L z ∈ U := by simpa [L,U] using hz
    have eq := L.iteratedFDerivWithin_comp_right reg ou.uniqueDiffOn
      ((ou.preimage L.continuous).uniqueDiffOn) zL (i:=k) (by simp)
    rw [iteratedFDerivWithin_of_isOpen k (ou.preimage L.continuous) zL,
      iteratedFDerivWithin_of_isOpen k ou zL] at eq
    have same : (H ∘ trans) ∘ L = (fun a:X=>H (p,a)) := by funext a; simp [trans,L]
    rw [same] at eq
    change _ = (iteratedFDeriv ℝ k H (p,z)).compContinuousLinearMap (fun _=>L)
    rw [eq]
    change (iteratedFDeriv ℝ k (fun q : P×X=>H ((p,(0:X))+q)) (L z)).compContinuousLinearMap _=_
    rw [iteratedFDeriv_comp_add_left]
    simp [L]
  have read : Continuous (fun q:X×Θ=>(key q.2,q.1)) := (ck.comp continuous_snd).prodMk continuous_fst
  apply ((pull.continuous.comp_continuousOn (cont.comp read.continuousOn
    (fun q hq=>⟨mem_univ _,hq.1⟩)))).congr
  exact fun q hq=>slice _ _ hq.1

private theorem smooth_masked_chart_position
    (e ob:OpenPartialHomeomorph M Model) (he:e∈maximalAtlas IM ∞ M) (ho:ob∈maximalAtlas IM ∞ M)
    (α:M→ℝ) (hα:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (support:tsupport α⊆e.source)
    (φ:P×Model→PhysicalTarget) (reg:ContDiff ℝ ∞ φ) (b:ℝ) :
    ContDiffOn ℝ ∞ (fun q:P×Model=>b • (α (ob.symm q.2) • φ (q.1,e (ob.symm q.2))))
      (univ ×ˢ ob.target) := by
  intro q hq
  have target := hq.2
  have obs := contMDiffAt_symm_of_mem_maximalAtlas ho target
  by_cases hit:ob.symm q.2∈e.source
  · have a : ContDiffAt ℝ ∞ (fun u:Model=>α (ob.symm u)) q.2 :=
      ((hα (ob.symm q.2)).comp q.2 obs).contDiffAt
    have back : ContDiffAt ℝ ∞ (fun u:Model=>e (ob.symm u)) q.2 :=
      ((contMDiffAt_of_mem_maximalAtlas he hit).comp q.2 obs).contDiffAt
    exact (((a.comp q contDiffAt_snd).smul
      (reg.contDiffAt.comp q (contDiffAt_fst.prodMk (back.comp q contDiffAt_snd)))).const_smul b).contDiffWithinAt
  · have out : ob.symm q.2∉tsupport α := fun h=>hit (support h)
    have «near» : ∀ᶠ u in 𝓝 q.2,ob.symm u∉tsupport α :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds target)).preimage_mem_nhds
        ((isClosed_tsupport α).isOpen_compl.mem_nhds out)
    have zero : (fun t:P×Model=>b • (α (ob.symm t.2) • φ (t.1,e (ob.symm t.2)))) =ᶠ[𝓝 q] fun _=>0 :=
      Filter.eventually_of_mem (continuousAt_snd.preimage_mem_nhds «near») fun t ht=>by
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport ht,zero_smul,smul_zero]
    exact (contDiffAt_const.congr_of_eventuallyEq zero).contDiffWithinAt

theorem chartForm_eq_of_slots {F G : ChartForm Model}
    (same:∀i j,F (nativeSlotBasis n i) (nativeSlotBasis n j)=G (nativeSlotBasis n i) (nativeSlotBasis n j)) :
    F=G := by
  have line (i:Fin n) : F (nativeSlotBasis n i)=G (nativeSlotBasis n i) := by
    have h : (F (nativeSlotBasis n i)).toLinearMap=(G (nativeSlotBasis n i)).toLinearMap :=
      (nativeSlotBasis n).ext (fun j=>same i j)
    exact ContinuousLinearMap.ext fun v=>DFunLike.congr_fun h v
  have h : F.toLinearMap=G.toLinearMap := (nativeSlotBasis n).ext line
  exact ContinuousLinearMap.ext fun v=>DFunLike.congr_fun h v

private theorem whole_pair_joint_jets (V : GlobalSamplingPrimary Θ n M)
    (ob : OpenPartialHomeomorph M Model) (ho : ob∈maximalAtlas IM ∞ M)
    (key : Θ→P) (ck : Continuous key) (u v : P×Model→PhysicalTarget)
    (su : ContDiffOn ℝ ∞ u (univ ×ˢ ob.target)) (sv : ContDiffOn ℝ ∞ v (univ ×ˢ ob.target))
    (realEq : ∀θ z,z∈ob.target→V.realPosition θ (ob.symm z)=u (key θ,z))
    (imagEq : ∀θ z,z∈ob.target→V.imagPosition θ (ob.symm z)=v (key θ,z)) (k:ℕ) :
    ContinuousOn (fun q:Model×Θ=>iteratedFDeriv ℝ k (V.chartMean ob q.2) q.1) (ob.target ×ˢ univ) := by
  let U : Set (P×Model):=univ ×ˢ ob.target
  have ou : IsOpen U:=isOpen_univ.prod ob.open_target
  let dir:=fun (w:P×Model→PhysicalTarget) (i:Fin n) (q:P×Model)=>
    fderiv ℝ w q ((0:P),nativeSlotBasis n i)
  let coeff:=fun (q:P×Model) (ij:Fin n×Fin n)=>(1/2:ℝ)*
    (inner ℝ (dir u ij.1 q) (dir u ij.2 q)+inner ℝ (dir v ij.1 q) (dir v ij.2 q))
  let H:=fun q:P×Model=>materialSlotForm (coeff q)
  have regDir (w:P×Model→PhysicalTarget) (sw:ContDiffOn ℝ ∞ w U) (i:Fin n) :
      ContDiffOn ℝ ∞ (dir w i) U :=
    (sw.fderiv_of_isOpen ou (m:=∞) (by simp)).clm_apply contDiffOn_const
  have reg : ContDiffOn ℝ ∞ H U := by
    unfold H materialSlotForm
    refine ContDiffOn.sum (fun i _=>ContDiffOn.sum (fun j _=>?_))
    have real := (regDir u su i).inner ℝ (regDir u su j)
    have imag := (regDir v sv i).inner ℝ (regDir v sv j)
    exact ((real.add imag).const_smul (1/2:ℝ)).smul contDiffOn_const
  have read (θ:Θ) : EqOn (V.chartMean ob θ) (fun z=>H (key θ,z)) ob.target := by
    intro z hz
    have jet (w:P×Model→PhysicalTarget) (sw:ContDiffOn ℝ ∞ w U)
        (f:M→PhysicalTarget) (sf:ContMDiff IM 𝓘(ℝ,PhysicalTarget) ∞ f)
        (same:∀x∈ob.target,f (ob.symm x)=w (key θ,x)) (i:Fin n) :
        weightChartVelocity ob f z (nativeSlotBasis n i) = dir w i (key θ,z) := by
      have «near» : (f ∘ (ob.symm:Model→M)) =ᶠ[𝓝 z] (fun x=>w (key θ,x)) :=
        Filter.eventually_of_mem (ob.open_target.mem_nhds hz) (fun x hx=>same x hx)
      have st : DifferentiableAt ℝ w (key θ,z) := (sw.contDiffAt (ou.mem_nhds ⟨trivial,hz⟩)).differentiableAt (by simp)
      have ins : HasFDerivAt (fun x:Model=>(key θ,x)) (ContinuousLinearMap.inr ℝ P Model) z := hasFDerivAt_prodMk_right _ _
      have deriv := (st.hasFDerivAt.comp z ins).fderiv
      have hrepr : weightChartVelocity ob f z (nativeSlotBasis n i) =
          fderiv ℝ (f ∘ (ob.symm : Model → M)) z (nativeSlotBasis n i) :=
        (fderiv_chart_repr_apply f ob ho hz (sf.contMDiffAt.mdifferentiableAt (by simp))
          (nativeSlotBasis n i)).symm
      rw [hrepr,«near».fderiv_eq (𝕜:=ℝ)]
      exact congrArg (fun L : Model →L[ℝ] PhysicalTarget => L (nativeSlotBasis n i)) deriv
    apply chartForm_eq_of_slots
    intro i j
    change (1/2:ℝ)*(inner ℝ (weightChartVelocity ob (V.realPosition θ) z _) (weightChartVelocity ob (V.realPosition θ) z _) +
      inner ℝ (weightChartVelocity ob (V.imagPosition θ) z _) (weightChartVelocity ob (V.imagPosition θ) z _)) =
      materialSlotForm (coeff (key θ,z)) (nativeSlotBasis n i) (nativeSlotBasis n j)
    rw [materialSlotForm_read,jet _ su _ (V.realSmooth θ) (realEq θ) i,jet _ su _ (V.realSmooth θ) (realEq θ) j,
      jet _ sv _ (V.imagSmooth θ) (imagEq θ) i,jet _ sv _ (V.imagSmooth θ) (imagEq θ) j]
  apply (joint_spatial_derivative H ob.target ob.open_target reg key ck k).congr
  intro q hq
  exact ((read q.2).eventuallyEq_of_mem (ob.open_target.mem_nhds hq.1)).iteratedFDeriv ℝ k |>.eq_of_nhds


private def markedPositionPair {J : Type*} [Fintype J]
    (m : P→PolynomialMark J n (criticalDim n)) (χ:Model→ℝ)
    (coord : Fin n→Model→L[ℝ]ℝ) (grade:J→ℕ) (multi:J→Fin n→ℕ)
    (ρ d:ℝ) (x:Model) (b:Bool) (q:P×Model) : PhysicalTarget :=
  let M₀:=m q.1
  let amp:=M₀.chartAmplitude χ coord grade multi true
  if b then imagPosition M₀.frequency (amp false ρ) (amp true ρ) x d q.2
  else realPosition M₀.frequency (amp false ρ) (amp true ρ) x d q.2

private theorem markedPositionPair_smooth {J : Type*} [Fintype J]
    [FiniteDimensional ℝ P] (m:P→PolynomialMark J n (criticalDim n)) (sm:PolynomialMarkSmooth m)
    (χ:Model→ℝ) (sχ:ContDiff ℝ ∞ χ) (coord:Fin n→Model→L[ℝ]ℝ)
    (grade:J→ℕ) (multi:J→Fin n→ℕ) (ρ d:ℝ) (x:Model) (b:Bool) :
    ContDiff ℝ ∞ (markedPositionPair m χ coord grade multi ρ d x b) := by
  let arg:=fun q:P×Model=>offset x d q.2
  have sa : ContDiff ℝ ∞ arg := (contDiff_snd.sub contDiff_const).const_smul d⁻¹
  let angle:=fun q:P×Model=>phase (m q.1).frequency x q.2 / d^2
  have sc : ContDiff ℝ ∞ angle := ((sm.frequency.comp contDiff_fst).clm_apply
    (contDiff_snd.sub contDiff_const)).div_const _
  let amp := fun (b:Bool) (q:P×Model)=>positionAmplitude
    ((m q.1).chartAmplitude χ coord grade multi true b ρ) x d q.2
  have shp (c:Bool) : ContDiff ℝ ∞ (amp c) := by
    have core := (GaussianPrimary.chartAmplitude_joint m sm χ sχ coord grade multi
      (fun _=>ρ) contDiff_const c).comp (contDiff_fst.prodMk sa)
    exact (((envelope_smooth.comp sa).smul core).const_smul (d^2))
  cases b
  · have eq : markedPositionPair m χ coord grade multi ρ d x false = fun q => Real.cos (angle q) • amp false q - Real.sin (angle q) • amp true q :=
      funext (fun q=>(position_rotation _ _ _ _ _ _).1)
    rw [eq]
    exact ((Real.contDiff_cos.comp sc).smul (shp false)).sub ((Real.contDiff_sin.comp sc).smul (shp true))
  · have eq : markedPositionPair m χ coord grade multi ρ d x true = fun q => Real.sin (angle q) • amp false q + Real.cos (angle q) • amp true q :=
      funext (fun q=>(position_rotation _ _ _ _ _ _).2)
    rw [eq]
    exact ((Real.contDiff_sin.comp sc).smul (shp false)).add ((Real.contDiff_cos.comp sc).smul (shp true))

/-- Both actual indicator positions of a placed packet have joint
spatial jets on every observer, including the chart boundary. On the
complement of the original amplitude support the two positions vanish
in one neighborhood simultaneously for all angles. -/
theorem gaussian_amplitude_observer_jets {L:Type*} [Fintype L] {P:Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {Kθ:Set P}
    {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {a:L} {G:CenteredGaussianMenu Kθ n}
    {K W:Set Model} {ρ:ℝ→ℝ} (plan:GaussianSourcePlan G site a K W ρ)
    {d:ℝ} (hd:d∈Ioc 0 plan.cap) {x:Model} (hx:x∈plan.tube.centerWindow)
    (mark:P→PolynomialMark (Fin G.size) n (criticalDim n)) (sm:PolynomialMarkSmooth mark)
    (atMark:∀θ:Kθ,mark θ.val=G.mark θ (d,x))
    (α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (supp:tsupport α⊆(site.chart a).source)
    (density:ℝ) (ob:OpenPartialHomeomorph M Model) (ho:ob∈maximalAtlas IM ∞ M) (k:ℕ) :
    let pair:=(materialAmplitudePrimary (plan.family d x) α reg).reweight (fun _=>density)
    ContinuousOn (fun q:Model×Kθ=>iteratedFDeriv ℝ k (pair.chartMean ob q.2) q.1)
      (ob.target ×ˢ univ) := by
  intro pair
  let e:=site.chart a
  have he : e∈maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  let φ:=markedPositionPair mark G.cutoff G.coordinate G.grade G.multi (ρ d) d x
  let h:=fun (b:Bool) (q:P×Model)=>Real.sqrt density • (α (ob.symm q.2) • φ b (q.1,e (ob.symm q.2)))
  have smooth (b:Bool) : ContDiffOn ℝ ∞ (h b) (univ ×ˢ ob.target) :=
    smooth_masked_chart_position e ob he ho α reg supp _ (markedPositionPair_smooth mark sm _ G.regularCutoff
      _ _ _ _ _ _ b) _
  apply whole_pair_joint_jets pair ob ho ((↑):Kθ→P) continuous_subtype_val
    (h false) (h true) (smooth false) (smooth true) _ _ k
  · intro θ z hz
    by_cases hit:ob.symm z∈e.source
    · obtain ⟨rr,_⟩ := plan.family_chart_germs hd hx θ (e.map_source hit)
      have same := rr.eq_of_nhds
      simp only [Function.comp_apply,e,OpenPartialHomeomorph.left_inv _ hit] at same
      change Real.sqrt density • (α (ob.symm z) • (plan.family d x).realPosition θ (ob.symm z)) = _
      simp only [h,φ,markedPositionPair,Bool.false_eq_true,if_false,atMark θ,same,e]
    · have zero:=image_eq_zero_of_notMem_tsupport (fun hα=>hit (supp hα))
      change Real.sqrt density • (α (ob.symm z) • (plan.family d x).realPosition θ (ob.symm z)) =
        Real.sqrt density • (α (ob.symm z) • φ false (θ.val,e (ob.symm z)))
      rw [zero,zero_smul,zero_smul]
  · intro θ z hz
    by_cases hit:ob.symm z∈e.source
    · obtain ⟨_,ii⟩ := plan.family_chart_germs hd hx θ (e.map_source hit)
      have same := ii.eq_of_nhds
      simp only [Function.comp_apply,e,OpenPartialHomeomorph.left_inv _ hit] at same
      change Real.sqrt density • (α (ob.symm z) • (plan.family d x).imagPosition θ (ob.symm z)) = _
      simp only [h,φ,markedPositionPair,if_true,atMark θ,same,e]
    · have zero:=image_eq_zero_of_notMem_tsupport (fun hα=>hit (supp hα))
      change Real.sqrt density • (α (ob.symm z) • (plan.family d x).imagPosition θ (ob.symm z)) =
        Real.sqrt density • (α (ob.symm z) • φ true (θ.val,e (ob.symm z)))
      rw [zero,zero_smul,zero_smul]


def finiteRoomObservations {T : Type*} [TopologicalSpace T] {jCount labelCount:ℕ}
    (P₀:Fin labelCount→GlobalSamplingPrimary T n M) (obs:Fin jCount→OpenPartialHomeomorph M Model)
    (atlas:∀j,obs j∈maximalAtlas IM ∞ M) (windows:Fin jCount→Set Model)
    (comp:∀j,IsCompact (windows j)) (inside:∀j,windows j⊆(obs j).target) (m:ℕ)
    (paid:∀u j k,ContinuousOn (fun q:Model×T=>iteratedFDeriv ℝ k ((P₀ u).chartMean (obs j) q.2) q.1)
      ((obs j).target ×ˢ univ)) : GlobalPrimaryObservations (Fin labelCount) (Fin jCount) T n M m where
  primary:=P₀
  chart:=obs
  maximal:=atlas
  window:=windows
  compact:=comp
  inside:=inside
  jets:=fun u j k _=>paid u j k
  joint:=by
    intro j k _ q hq
    have z : q.1.2∈(obs j).target := inside j hq.1.2
    have get : Continuous (fun t:(Fin labelCount × Model) × T => (t.1.2,t.2)) :=
      (continuous_snd.comp continuous_fst).prodMk continuous_snd
    have localReg := ((paid q.1.1 j k).continuousAt
      (((obs j).open_target.prod isOpen_univ).mem_nhds ⟨z,trivial⟩)).comp get.continuousAt
    have same : ∀ᶠ t : (Fin labelCount × Model) × T in 𝓝 q, t.1.1=q.1.1 :=
      ((continuous_fst.comp continuous_fst).continuousAt.preimage_mem_nhds
        ((isOpen_discrete ({q.1.1}:Set (Fin labelCount))).mem_nhds rfl))
    exact (localReg.congr_of_eventuallyEq (same.mono (fun t eq=>by rw [eq]; rfl))).continuousWithinAt

private theorem centerWidthBuffer {X:Type*} [TopologicalSpace X]
    {K:Set X} (hK:IsCompact K) (U:Set (ℝ×X)) (op:IsOpen U)
    (atZero:∀x∈K,((0:ℝ),x)∈U) : ∃v>0,∀d∈Icc (0:ℝ) v,∀x∈K,(d,x)∈U := by
  have prod : ({(0:ℝ)}:Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨d,x⟩ ⟨hd,hx⟩
    obtain rfl : d=0 := hd
    exact atZero x hx
  obtain ⟨A,B,hA,_,center,allX,sub⟩ := generalized_tube_lemma isCompact_singleton hK op prod
  have zero : (0:ℝ)∈A:=center (mem_singleton 0)
  obtain ⟨v,pos,small⟩:=Metric.mem_nhds_iff.mp (hA.mem_nhds zero)
  refine ⟨v/2,half_pos pos,?_⟩
  intro d hd x hx
  apply sub
  refine ⟨small ?_,allX hx⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hd.1]
  linarith [hd.2]


end JointMaterialPrimary

section ElectedAngularObservations

open _root_.CriticalEmbedding.Endpoint GaussianPrimary MeasureTheory Metric IsManifold
open scoped ENNReal NNReal

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)}
  {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

local notation "coreOf" x:arg => (R x).center

/-- The scale is bought for all original occupied collars before the
mesh is specified. On every subsequently selected finite list of
centers and labels, the actual globally placed two-position family is
a simultaneous observation of all its spatial jets in any finite
list of maximal charts. Its positive density is the truncation of the
single global recursion, with the original angular coordinates. -/
private local instance roomCommonBody_compact (x : M) :
    CompactSpace (R x).packet.commonBody :=
  isCompact_iff_compactSpace.mp
    (materialProductBody_compact (R x).packet.arity _ (R x).compact)

theorem ReachedGaussianPartition.sharedTargets_observations (order:ℕ) :
    let N:=E₀.equation R
    let G:=E₀.gaussian R order
    ∃minimum>0,∀C:ℝ,minimum≤C→∀p:ℕ,
      let stages:=E₀.sharedTargets R order C
      let K:=fun i:↥E₀.labels=>Metric.closedBall (coreOf i.val) (E₀.width i.val)
      let value:=fun (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (z:(N i).domain) (d:ℝ)=>
        ∑ j:Fin (p+1),d^j.val*(stages j.val).intensities R E₀ j.val C i z
          ((G i).labels z a).1 ((G i).labels z a).2
      ∃η>0,∀d∈Ioc (0:ℝ) η,∀(i:↥E₀.labels) (m points observers:ℕ)
        (slot:Fin points→Fin (R i.val).packet.count) (x:Fin points→(N i).domain),
        (∀l,(x l).val∈K i) →
        ∀ (ob:Fin observers→OpenPartialHomeomorph M Model) (_:∀b,ob b∈maximalAtlas IM ∞ M)
          (W:Fin observers→Set Model) (_:∀b,IsCompact (W b)) (_:∀b,W b⊆(ob b).target),
        (∀l,0<value i (slot l) (x l) d * ((R i.val).packet.density (slot l):ℝ)) ∧
        ∃A:GlobalPrimaryObservations (Fin points) (Fin observers) (R i.val).packet.commonBody n M m,
          A.primary=(fun l=>(materialAmplitudePrimary (((G i).plan (slot l)).family d (x l).val)
            (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1).reweight
              (fun _=>value i (slot l) (x l) d * ((R i.val).packet.density (slot l):ℝ))) ∧ A.chart=ob ∧ A.window=W ∧
          ∀vmax ε:ℝ,0≤vmax→0<ε→∃Q:OriginalAngularAtoms (G i).law₀,
            (∀j,0<Real.sqrt (Q.weight j)) ∧ (∑j,(Real.sqrt (Q.weight j))^2=(G i).law₀.real univ) ∧
            (∀l b,∀z∈W b,∀k≤m,∀v,0≤v → v≤vmax→
              v^k*‖iteratedFDeriv ℝ k (Q.diagonal (A.primary l) (ob b)-A.continuum (G i).law₀ l b) z‖ < ε) ∧
            ∀l (wave:Fin Q.count→ℝ) (carrier:WeightCarrierTable (Q.weightField (A.primary l) wave)),
              ∀ b z u w,(∑j:Fin (Q.weightField (A.primary l) wave).count,
                fourierHermitianPair (weightFourierVelocity (Q.weightField (A.primary l) wave) carrier.phase
                  (ob b) (some j) z u) (weightFourierVelocity (Q.weightField (A.primary l) wave) carrier.phase
                  (ob b) (some j) z w))=Q.diagonal (A.primary l) (ob b) z u w := by
  classical
  intro N G
  obtain ⟨minimum,hmin,paid⟩:=E₀.sharedTargets_positive R order
  refine ⟨minimum,hmin,?_⟩
  intro C enough p stages K value
  obtain ⟨v,hv,_,plans,positive⟩:=paid C enough p
  let cert:=fun (i:↥E₀.labels) (a:Fin (R i.val).packet.count)=>(stages 0).coefficient R E₀ order 0 C i a
  have housed (i:↥E₀.labels) : K i⊆(N i).domain := (E₀.buffer i.val).2.trans inter_subset_left
  choose cap hp covers using fun (i:↥E₀.labels) (a:Fin (R i.val).packet.count)=>
    centerWidthBuffer (isCompact_closedBall (coreOf i.val) (E₀.width i.val))
      (cert i a).buffer (cert i a).openBuffer (fun x hx=>(cert i a).centers x (housed i hx))
  have small : ∀ᶠ b in 𝓝[>] (0:ℝ),∀i:↥E₀.labels,∀a:Fin (R i.val).packet.count,b<cap i a :=
    eventually_all.mpr (fun i=>eventually_all.mpr fun a=>(eventually_lt_nhds (hp i a)).filter_mono nhdsWithin_le_nhds)
  have pos : ∀ᶠ b in 𝓝[>] (0:ℝ),0<b := self_mem_nhdsWithin
  obtain ⟨v',hv',all⟩:=(pos.and small).exists
  refine ⟨min v v',lt_min hv hv',?_⟩
  intro d hd i m points observers slot x hits ob atlas W compact inside
  have below : d≤v:=hd.2.trans (min_le_left _ _)
  refine ⟨fun l=>mul_pos (positive d ⟨hd.1.le,below⟩ i (slot l) (x l) (hits l))
    ((R i.val).packet.density_strict (R i.val).haar (R i.val).compact (slot l)),?_⟩
  let prim:=fun l:Fin points=>(materialAmplitudePrimary (((G i).plan (slot l)).family d (x l).val)
    (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1).reweight (fun _=>value i (slot l) (x l) d * ((R i.val).packet.density (slot l):ℝ))
  have jets (l:Fin points) (b:Fin observers) (k:ℕ) :
      ContinuousOn (fun q:Model×(R i.val).packet.commonBody=>iteratedFDeriv ℝ k ((prim l).chartMean (ob b) q.2) q.1)
        ((ob b).target ×ˢ univ) := by
    let a:=slot l
    let E₁:=cert i a
    have inBuf : (d,(x l).val)∈E₁.buffer :=
      covers i a d ⟨hd.1.le,hd.2.trans ((min_le_right _ _).trans (all i a).le)⟩ _ (hits l)
    let Q:=fun θ=>E₁.raw (θ,(d,(x l).val))
    have sr : PolynomialMarkSmooth Q := by
      let φ:=fun θ : ((j:Fin (R i.val).packet.count)→NativeMarkSource 96 ((R i.val).packet.arity j))=> (θ,(d,(x l).val))
      have sf : ContDiff ℝ ∞ φ:=contDiff_id.prodMk contDiff_const
      exact ⟨E₁.smooth.width.comp sf,E₁.smooth.weight.comp sf,E₁.smooth.frequency.comp sf,
        E₁.smooth.damping.comp sf,E₁.smooth.chirp.comp sf,
        fun u=>(E₁.smooth.realCoeff u).comp sf,fun u=>(E₁.smooth.imagCoeff u).comp sf⟩
    have footprint : tsupport (E₀.amplitude R i)⊆(site.chart (owner i.val)).source := by
      rw [((E₀.amplitude_data R).1 i).2.2.1]
      exact (E₀.subordinate i).trans inter_subset_left
    exact gaussian_amplitude_observer_jets ((G i).plan a) ⟨hd.1,below.trans (plans i a)⟩ (E₁.placed _ inBuf)
      Q sr (E₁.marks _ inBuf) (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 footprint
      (value i a (x l) d * ((R i.val).packet.density a:ℝ)) (ob b) (atlas b) k
  let V:=finiteRoomObservations prim ob atlas W compact inside m jets
  letI : CompactSpace (R i.val).packet.commonBody := isCompact_iff_compactSpace.mp (G i).compactAngle
  letI := (G i).law₀_finite
  exact ⟨V,rfl,rfl,rfl,fun vmax ε hmax he=>exists_positive_global_primary_weight V (G i).law₀ vmax ε hmax he⟩

end ElectedAngularObservations

section PositiveMaterialWidth

open _root_.CriticalEmbedding.Endpoint GaussianPrimary MeasureTheory Metric CriticalEmbedding.Convergence
open scoped ENNReal NNReal

variable {Ω L I : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [Fintype I] [Fintype L] {Kθ : Set Ω}
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}

/-- The original signed density and mark agree with their certified
material values on a whole positive-width collar. The same collar
retains half the original quadratic damping floor at every angle. -/
theorem positive_original_material_tube (a : I) (E₁ : G.Coefficients a t)
    (K : Set Model) (compact : IsCompact K) (inside : K ⊆ N.domain) :
    ∃ cap > 0, cap ≤ 1 ∧
      (∀ d, |d| ≤ cap → ∀ z ∈ K, (d,z) ∈ E₁.buffer) ∧
      ∀ θ ∈ Kθ, ∀ d, |d| ≤ cap → ∀ z ∈ K, ∀ y : Model,
        (E₁.floor.choose/2)*‖y‖^2 ≤ (E₁.raw (θ,(d,z))).damping y y := by
  let c := E₁.floor.choose
  have hc : 0 < c := E₁.floor.choose_spec.1
  let shift := fun q : ℝ × (Ω × Model) =>
    (E₁.raw (q.2.1,(q.1,q.2.2))).damping - (E₁.raw (q.2.1,(0,q.2.2))).damping
  have cont : Continuous shift := by
    apply Continuous.sub
    · exact E₁.smooth.damping.continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    · exact E₁.smooth.damping.continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
  obtain ⟨u,hu,V,_,all,«near»⟩ := exists_material_track_tube (Kθ ×ˢ K)
    (G.compactAngle.prod compact) (Iio (c/2)) isOpen_Iio
    (fun q=>‖shift q‖) (fun _ _=>cont.norm.continuousAt) (by
      rintro ⟨θ,z⟩ _
      change ‖(E₁.raw (θ,(0,z))).damping - (E₁.raw (θ,(0,z))).damping‖ < c/2
      simpa using half_pos hc)
  obtain ⟨v,hv,W,_,contains,buffer⟩ := exists_material_width_tube K compact E₁.buffer E₁.openBuffer
    (fun z hz=>E₁.centers z (inside hz))
  let cap := min 1 (min u v)
  have underU : cap≤u := (min_le_right _ _).trans (min_le_left _ _)
  have underV : cap≤v := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cap,lt_min one_pos (lt_min hu hv),min_le_left _ _,
    fun d hd z hz=>buffer d (hd.trans underV) z (contains hz),?_⟩
  intro θ hθ d hd z hz y
  let T := shift (d,(θ,z))
  have normT : ‖T‖ ≤ c/2 := («near» d (hd.trans underU) (θ,z) (all ⟨hθ,hz⟩)).le
  have lower := E₁.floor.choose_spec.2 (θ,((0:ℝ),z)) ⟨hθ,rfl,E₁.contains (inside hz)⟩ y
  have err : ‖T y y‖ ≤ (c/2)*‖y‖^2 := calc
    ‖T y y‖ ≤ ‖T y‖*‖y‖ := (T y).le_opNorm y
    _ ≤ (‖T‖*‖y‖)*‖y‖ := mul_le_mul_of_nonneg_right (T.le_opNorm y) (norm_nonneg _)
    _ ≤ (c/2*‖y‖)*‖y‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right normT (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring
  have value : T y y = (E₁.raw (θ,(d,z))).damping y y - (E₁.raw (θ,(0,z))).damping y y := rfl
  have e := (neg_le_abs (T y y)).trans (show |T y y| ≤ (c/2)*‖y‖^2 by exact err)
  rw [value] at e
  change c*‖y‖^2≤_ at lower
  change (c/2)*‖y‖^2≤_
  linarith

/-- One tag reads either a full two-slot Hermitian mean or one of the
two position terms in the derivative of the actual material amplitude. -/
def translatedPacketSlot {J P : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (menu : GrowingPrimaryMenu J P n)
    (slot : (Model × Model) ⊕ Option Model) : P × Model → ℝ :=
  match slot with
  | .inl uv => menu.fullSlot uv.1 uv.2
  | .inr v => positionMassRead menu v

/-- Price the actual derivatives on any prescribed compact width
interval having the indicated physical damping floor. The width is
an input and is independent of the derivative and Taylor orders. -/
theorem original_slot_price_at_width_of_floor (a:I) (E₁:G.Coefficients a t) (K:Set Model) (compact:IsCompact K)
    (cap rate:ℝ) (ratePos:0<rate) (coercive:∀θ∈Kθ,∀d,|d|≤cap→∀z∈K,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (order:ℕ),
      let read:=translatedPacketSlot (originalPositionMenu G a E₁) slot
      ContDiff ℝ ∞ read ∧ ∃B>0,∀θ∈Kθ,∀d,|d|≤cap→∀z∈K,∀y:Model,∀j≤order,
        ‖iteratedFDeriv ℝ j read ((θ,(d,z)),y)‖≤B*Real.exp (-(rate/4)*‖y‖^2) := by
  let U := Kθ ×ˢ (Icc (-cap) cap ×ˢ K)
  let menu := GaussianSourcePlan.angularMenu (G.menu a) E₁.raw E₁.smooth E₁.density E₁.smoothDensity U
    (G.compactAngle.prod (isCompact_Icc.prod compact)) (rate/2)
    (half_pos ratePos) (by
      rintro ⟨θ,d,x⟩ ⟨hθ,hd,hx⟩ y
      exact coercive θ hθ d (abs_le.mpr hd) x hx y)
  intro test slot order read
  have paid : ContDiff ℝ ∞ (translatedPacketSlot menu slot) ∧
      ∃ B>0,∀p∈menu.parameters,∀ y:Model,∀ j≤order,
        ‖iteratedFDeriv ℝ j (translatedPacketSlot menu slot) (p,y)‖
          ≤B*Real.exp (-(menu.dampingFloor/2)*‖y‖^2) := by
    cases slot with
    | inl uv => exact ⟨menu.fullSlot_smooth uv.1 uv.2,menu.fullSlot_mixed_price (G.menu a).plateau uv.1 uv.2 order⟩
    | inr v => exact positionMassRead_price menu (G.menu a).plateau test v order
  have agree : read = translatedPacketSlot menu slot := by cases slot <;> rfl
  rw [agree]
  obtain ⟨smooth,B,hB,bound⟩ := paid
  refine ⟨smooth,B,hB,?_⟩
  intro θ hθ d hd x hx y j hj
  have h := bound (θ,(d,x)) ⟨hθ,abs_le.mp hd,hx⟩ y j hj
  change _ ≤ B*Real.exp (-(rate/2/2)*‖y‖^2) at h
  rwa [show rate/2/2=rate/4 by ring] at h

theorem original_slot_price_at_width (a:I) (E₁:G.Coefficients a t) (K:Set Model) (compact:IsCompact K)
    (cap:ℝ) (coercive:∀θ∈Kθ,∀d,|d|≤cap→∀z∈K,∀y:Model,
      (E₁.floor.choose/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (order:ℕ),
      let read:=translatedPacketSlot (originalPositionMenu G a E₁) slot
      ContDiff ℝ ∞ read ∧ ∃B>0,∀θ∈Kθ,∀d,|d|≤cap→∀z∈K,∀y:Model,∀j≤order,
        ‖iteratedFDeriv ℝ j read ((θ,(d,z)),y)‖≤B*Real.exp (-(E₁.floor.choose/4)*‖y‖^2) :=
  original_slot_price_at_width_of_floor G a E₁ K compact cap E₁.floor.choose E₁.floor.choose_spec.1 coercive


theorem positive_original_slot_price (a : I) (E₁ : G.Coefficients a t)
    (K : Set Model) (compact : IsCompact K) (inside : K ⊆ N.domain) :
    ∃ cap > 0, cap ≤ 1 ∧ (∀ d, |d|≤cap → ∀ x∈K, (d,x)∈E₁.buffer) ∧
      ∀ (test : Fin n) (slot : (Model × Model) ⊕ Option Model) (order : ℕ),
        let read := translatedPacketSlot (originalPositionMenu G a E₁) slot
        ContDiff ℝ ∞ read ∧ ∃ B>0,∀θ∈Kθ,∀ d, |d|≤cap → ∀ x∈K,∀ y : Model,∀ j≤order,
          ‖iteratedFDeriv ℝ j read ((θ,(d,x)),y)‖ ≤ B*Real.exp (-(E₁.floor.choose/4)*‖y‖^2) := by
  obtain ⟨cap,pos,one,buffer,coercive⟩ := positive_original_material_tube G a E₁ K compact inside
  exact ⟨cap,pos,one,buffer,original_slot_price_at_width G a E₁ K compact cap coercive⟩

/-- All intermediate centers of a packet whose scaled offset meets
the actual compact cutoff stay in the paid material ball. The radius
is independent of the subsequently chosen offset. -/
theorem positive_offset_collar (c:Model) {r L:ℝ} (hr:0<r) (hL:0<L) :
    ∃ η>0, η≤1 ∧ ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖Real.sqrt d • y‖≤L → ∀s∈Icc (0:ℝ) d,z-s•y∈closedBall c r := by
  let a := r/(2*L)
  have ha : 0<a := div_pos hr (by positivity)
  refine ⟨min 1 (a^2),lt_min one_pos (pow_pos ha _),min_le_left _ _,?_⟩
  intro d hd z hz y hy s hs
  have hsq : Real.sqrt d ≤ a := by
    simpa [Real.sqrt_sq ha.le] using Real.sqrt_le_sqrt (hd.2.trans (min_le_right _ _))
  have hprod : Real.sqrt d * ‖y‖≤L := by
    simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg d)] using hy
  have dh : d*‖y‖ ≤ r/2 := calc
    _ = Real.sqrt d * (Real.sqrt d * ‖y‖) := by rw [← mul_assoc,Real.mul_self_sqrt hd.1.le]
    _ ≤ a*L := mul_le_mul hsq hprod (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ha.le
    _ = _ := by dsimp [a]; field_simp [hL.ne'] <;> ring
  have ds : dist (z-s•y) z ≤ r/2 := by
    rw [dist_eq_norm,show z-s•y-z= -(s•y) by abel,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans dh
  exact (dist_triangle (z-s•y) z c).trans (by
    have := mem_closedBall.mp hz
    linarith)

/-- With inverse radius d^ν the material displacement is at most
(d/d^ν)L whenever the cutoff sees the offset. The strict upper bound
on ν pays this before integrating any translated Taylor derivative. -/
theorem power_offset_collar_of_ratio (c:Model) {r L d ρ:ℝ} (hd:0<d) (hρ:0<ρ)
    (ratio:(d/ρ)*L≤r/2) {z y:Model} (hz:z∈closedBall c (r/2)) (hy:‖ρ•y‖≤L)
    {s:ℝ} (hs:s∈Icc (0:ℝ) d) : z-s•y∈closedBall c r := by
  have scale:ρ*‖y‖≤L:=by simpa [norm_smul,Real.norm_eq_abs,abs_of_pos hρ] using hy
  have dmag:d*‖y‖≤r/2:=calc
    _ = (d/ρ)*(ρ*‖y‖):=by rw [←mul_assoc,div_mul_cancel₀ d hρ.ne']
    _ ≤ (d/ρ)*L:=mul_le_mul_of_nonneg_left scale (div_nonneg hd.le hρ.le)
    _ ≤ _ :=ratio
  have bound:dist (z-s•y) z≤r/2:=by
    rw [dist_eq_norm,show z-s•y-z= -(s•y) by abel,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans dmag
  exact (dist_triangle (z-s•y) z c).trans (by have := mem_closedBall.mp hz; linarith)

theorem positive_power_offset_collar (c:Model) {r L:ℝ} (hr:0<r) (hL:0<L)
    (ν:ℝ) (small:ν<1) :
    ∃η>0,η≤1 ∧ ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,‖d^ν • y‖≤L →
      ∀s∈Icc (0:ℝ) d,z-s•y∈closedBall c r := by
  let cap:=(r/(2*L))^((1-ν)⁻¹)
  have pos:0<cap:=Real.rpow_pos_of_pos (div_pos hr (by positivity)) _
  refine ⟨min 1 cap,lt_min one_pos pos,min_le_left _ _,?_⟩
  intro d hd z hz y hy s hs
  have exp:0<1-ν:=sub_pos.mpr small
  have bounded:=Real.rpow_le_rpow hd.1.le (hd.2.trans (min_le_right 1 cap)) exp.le
  change d^(1-ν)≤((r/(2*L))^((1-ν)⁻¹))^(1-ν) at bounded
  rw [Real.rpow_inv_rpow (div_nonneg hr.le (by positivity)) exp.ne',Real.rpow_sub hd.1,Real.rpow_one] at bounded
  apply power_offset_collar_of_ratio c hd.1 (Real.rpow_pos_of_pos hd.1 ν) _ hz hy hs
  apply (mul_le_mul_of_nonneg_right bounded hL.le).trans_eq
  field_simp [hL.ne']
  <;> ring

end PositiveMaterialWidth
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
