import CriticalEmbedding.Endpoint.SpatialPrimaryPolarization
import CriticalEmbedding.Endpoint.PhysicalHermiteTransport

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter MeasureTheory Module
open scoped Classical BigOperators ContDiff Topology InnerProductSpace NNReal ENNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096

variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n

section ActualHermiteWhitening

open Matrix CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped MatrixOrder ComplexOrder RealInnerProductSpace

/-- The scalar quadratic evaluated by the selected packet is the real matrix
quadratic of its original imaginary Hessian in the same offset coordinates. -/
private theorem physical_damping_matrix (H:Matrix (Fin n) (Fin n) ℂ) (u v:Model) :
    markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u v =
      inner ℝ u (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (H.map Complex.im) v) := by
  rw [markHessianForm_apply,materialPhaseBilinear_apply,Matrix.inner_toEuclideanCLM]
  change ((fun i:Fin n↦(u i:ℂ)) ⬝ᵥ
    H *ᵥ (fun i:Fin n↦(v i:ℂ))).im=_
  simp [Matrix.mulVec,dotProduct,Complex.mul_im,Finset.mul_sum]

/-- A real positive square root complexifies to the positive square root used
in the actual two-column symbol. The fourth root witnesses complex positivity. -/
private theorem physical_imaginary_square_root (H:Matrix (Fin n) (Fin n) ℂ)
    (positive:(H.map Complex.im).PosDef) :
    CFC.sqrt (phaseImaginaryWeight H) =
      (CFC.sqrt (H.map Complex.im)).map Complex.ofRealHom := by
  let A:=H.map Complex.im
  let S:=CFC.sqrt A
  let V:=CFC.sqrt S
  have sS:S*S=A:=by simpa [S,pow_two] using CFC.sq_sqrt A positive.posSemidef.nonneg
  have vV:V*V=S:=by simpa [V,pow_two] using CFC.sq_sqrt S (CFC.sqrt_nonneg A)
  have herm: (V.map Complex.ofRealHom)ᴴ=V.map Complex.ofRealHom := by
    ext i j
    have he:V j i=V i j:=congrFun (congrFun (CFC.sqrt_nonneg S).posSemidef.isHermitian.isSymm i) j
    simp [Matrix.conjTranspose_apply,he]
  apply CFC.sqrt_unique
  · change S.map Complex.ofRealHom * S.map Complex.ofRealHom = A.map Complex.ofRealHom
    rw [← Matrix.map_mul,sS]
  · change 0≤S.map Complex.ofRealHom
    calc
      0 ≤ (V.map Complex.ofRealHom)ᴴ * V.map Complex.ofRealHom :=
        (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
      _ = S.map Complex.ofRealHom := by rw [herm,←Matrix.map_mul,vV]

/-- The real whitening is constructed from the original two-jet; it reads
the original complex column weight and the packet's quadratic Gaussian. -/
theorem physical_packet_whitening (H:Matrix (Fin n) (Fin n) ℂ)
    (symmetric:H.transpose=H) (imaginary:(phaseImaginaryWeight H).PosDef)
    (m:ℝ) (positive:0<m) :
    let A:=H.map Complex.im
    let S:=CFC.sqrt A
    let Q:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    ∃ e:Model≃L[ℝ]Model,
      (∀x,e x=Real.sqrt (2*m) • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S x) ∧
      (∀x,‖e x‖^2=(2*m)*Q x x) ∧
      (∀(X:Matrix (Fin n) (Fin 2) ℂ),sqrtWeightedColumns (phaseImaginaryWeight H) X=
        S.map Complex.ofRealHom*X) ∧
      (∀x,Real.exp (-‖e x‖^2/4)=Real.exp (-(m/2)*Q x x)) := by
  intro A S Q
  have posQ:=markHessianForm_definite H (EuclideanSpace.equiv (Fin n) ℝ) symmetric imaginary
  have posA:A.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · apply Matrix.isHermitian_iff_isSymm.mpr
      ext i j
      exact congrArg Complex.im (congrFun (congrFun symmetric i) j)
    · intro x hx
      let u:Model:=WithLp.toLp 2 x
      have nz:u≠0 := by
        intro h
        apply hx
        exact congrArg WithLp.ofLp h
      have h:=posQ u nz
      rw [physical_damping_matrix,Matrix.inner_toEuclideanCLM] at h
      simpa only [star_trivial] using h
  let T:Model→L[ℝ]Model:=Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S
  have sq:S*S=A:=by simpa only [S,pow_two] using CFC.sq_sqrt A posA.posSemidef.nonneg
  have herm:S.IsHermitian:=(CFC.sqrt_nonneg A).posSemidef.isHermitian
  have adj:T.adjoint=T := by
    change star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S)=Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S
    rw [← map_star, show star S = S from herm.eq]
  have tt (x:Model): T (T x)=Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x := by
    rw [←sq,map_mul]; rfl
  have normT (x:Model):‖T x‖^2=Q x x := by
    rw [←real_inner_self_eq_norm_sq,←ContinuousLinearMap.adjoint_inner_right,adj,tt]
    exact (physical_damping_matrix H x x).symm
  let L:Model→L[ℝ]Model:=Real.sqrt (2*m) • T
  have normL (x:Model) : ‖L x‖^2=(2*m)*Q x x := by
    dsimp only [L];rw [ContinuousLinearMap.smul_apply,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
      Real.sq_sqrt (by positivity),normT]
  have zeroOnly (x:Model) (hx:L x=0):x=0 := by
    by_contra bad
    have strictly:0<(2*m)*Q x x:=mul_pos (by positivity) (posQ x bad)
    have z:=normL x
    rw [hx,norm_zero,zero_pow (by decide : 2≠0)] at z
    exact (lt_irrefl 0) (strictly.trans_eq z.symm)
  have inj:Function.Injective L:=fun x y h↦sub_eq_zero.mp (zeroOnly (x-y) (by rw [map_sub,h,sub_self]))
  let e:Model≃L[ℝ]Model:=(LinearEquiv.ofBijective L.toLinearMap
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) rfl).mp inj⟩).toContinuousLinearEquiv
  refine ⟨e,fun _↦rfl,normL,fun X↦?_,fun x↦?_⟩
  · unfold sqrtWeightedColumns
    rw [physical_imaginary_square_root H posA]
  · rw [show ‖e x‖^2=(2*m)*Q x x from normL x]
    congr 1;ring

/-- Both operator norms follow from the paid value bounds for the same
quadratic form. The lower floor also controls the inverse normalization. -/
theorem physical_whitening_norms (Q:Model→L[ℝ]Model→L[ℝ]ℝ)
    (e:Model≃L[ℝ]Model) (m floor cap:ℝ) (hm:0<m) (hf:0<floor)
    (hc:0≤cap) (identity:∀x,‖e x‖^2=(2*m)*Q x x)
    (lo:∀x,floor*‖x‖^2≤Q x x) (hi:‖Q‖≤cap) :
    ‖e.toContinuousLinearMap‖≤Real.sqrt (2*m*cap) ∧
    ‖e.symm.toContinuousLinearMap‖≤(Real.sqrt (2*m*floor))⁻¹ := by
  have hiQ (x:Model):Q x x≤cap*‖x‖^2 := by
    calc
      Q x x ≤ ‖Q x x‖ := le_abs_self _
      _ ≤ ‖Q x‖*‖x‖ := (Q x).le_opNorm x
      _ ≤ (cap*‖x‖)*‖x‖ := by
        exact mul_le_mul_of_nonneg_right ((Q.le_opNorm x).trans
          (mul_le_mul_of_nonneg_right hi (norm_nonneg x))) (norm_nonneg x)
      _ = _ := by ring
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    change ‖e x‖≤_
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [identity,mul_pow,Real.sq_sqrt (by positivity),mul_assoc (2*m) cap]
    exact mul_le_mul_of_nonneg_left (hiQ x) (by positivity)
  · let r:=Real.sqrt (2*m*floor)
    have hr:0<r:=Real.sqrt_pos.mpr (by positivity)
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le)
    intro x
    change ‖e.symm x‖≤r⁻¹*‖x‖
    rw [inv_mul_eq_div,le_div_iff₀ hr]
    apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hr.le) (norm_nonneg _)).mp
    rw [mul_pow,show r^2=2*m*floor from Real.sq_sqrt (by positivity)]
    have less:=mul_le_mul_of_nonneg_left (lo (e.symm x)) (show 0 ≤ 2*m by positivity)
    have value:=identity (e.symm x)
    rw [e.apply_symm_apply] at value
    rw [value]
    calc
      _ = (2*m)*(floor*‖e.symm x‖^2) := by ring
      _ ≤ _ := less

/-- Select the determinant fee before the particular matrix or label. It pays
both square-root Jacobians required by a unitary normalization of the two
opposite changes of variables. -/
theorem physical_whitening_jacobian_price (R:ℝ) :
    ∃ fee:ℝ,1≤fee ∧ ∀e:Model≃L[ℝ]Model,‖e.toContinuousLinearMap‖≤R →
      ‖e.symm.toContinuousLinearMap‖≤R →
      Real.sqrt |LinearMap.det e.toLinearEquiv.toLinearMap|≤fee ∧
      (Real.sqrt |LinearMap.det e.toLinearEquiv.toLinearMap|)⁻¹≤fee := by
  classical
  let det (L:Model→L[ℝ]Model) := L.det
  have continuous : Continuous det := ContinuousLinearMap.continuous_det
  obtain ⟨C,bound⟩:=(isCompact_closedBall (0:Model→L[ℝ]Model) R).bddAbove_image
    ((Real.continuous_sqrt.comp continuous.abs).continuousOn)
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  have paid (L:Model→L[ℝ]Model) (h:‖L‖≤R):Real.sqrt |det L|≤max 1 C :=
    (bound ⟨L,by simpa only [Metric.mem_closedBall,dist_zero_right] using h,rfl⟩).trans (le_max_right _ _)
  intro e fwd bwd
  refine ⟨paid e fwd,?_⟩
  have other:=paid e.symm bwd
  change Real.sqrt |(e.symm : Model →L[ℝ] Model).det| ≤ max 1 C at other
  rw [ContinuousLinearEquiv.det_coe_symm, abs_inv, Real.sqrt_inv] at other
  exact other

/-- The square root of the original determinant gives exactly the Lebesgue
normalization of the frozen spatial profile. -/
theorem physical_whitening_energy (e:Model≃L[ℝ]Model) (f:SchwartzMap Model ℂ) :
    let J:=|LinearMap.det e.toLinearEquiv.toLinearMap|
    0<J ∧ (∫x:Model,‖(Real.sqrt J:ℂ)*f (e x)‖^2)=∫x:Model,‖f x‖^2 := by
  intro J
  have jp:0<J:=abs_pos.mpr (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  refine ⟨jp,?_⟩
  have pull:(∫x:Model,‖f (e x)‖^2)=J⁻¹*(∫x:Model,‖f x‖^2) := by
    have meas : AEStronglyMeasurable (fun x : Model => ‖f x‖ ^ 2) (Measure.map e volume) :=
      (f.continuous.norm.pow 2).aestronglyMeasurable
    rw [← integral_map e.continuous.measurable.aemeasurable meas]
    rw [show Measure.map e volume=ENNReal.ofReal J⁻¹ • (volume:Measure Model) by
      have jac := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume:Measure Model)
        (f := e.toLinearEquiv.toLinearMap) (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
      rw [abs_inv] at jac
      exact jac]
    rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr jp.le),smul_eq_mul]
  simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg J),
    mul_pow,Real.sq_sqrt jp.le]
  rw [integral_const_mul,pull,←mul_assoc,mul_inv_cancel₀ jp.ne',one_mul]

end ActualHermiteWhitening

#print axioms physical_packet_whitening
#print axioms physical_whitening_norms
#print axioms physical_whitening_jacobian_price
#print axioms physical_whitening_energy

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
