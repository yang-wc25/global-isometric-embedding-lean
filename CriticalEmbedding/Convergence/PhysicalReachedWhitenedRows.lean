import CriticalEmbedding.Convergence.PhysicalReachedTransportPair
import CriticalEmbedding.Coefficients.PhysicalHermiteWhitening

/-! The chirp derivative and coordinate identities from the existing shape election section,
physical ordinary return rows (34171–34384), isolated at their actual inputs.
No physical chamber or continuity of a selected room occurs in these identities. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter MeasureTheory Module LineDeriv MvPolynomial Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Convergence CriticalEmbedding.NewBatch08
open NativeStress GlobalEmbedding.Paper.SymmetricSquareNorms
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence.ReachedNormal
open scoped Matrix MatrixOrder ComplexConjugate ComplexOrder Classical BigOperators ContDiff Topology
  InnerProductSpace RealInnerProductSpace NNReal ENNReal LineDeriv
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n

local notation "axisₛ" => (fun i:Fin n↦EuclideanSpace.single i (1:ℝ))

private theorem physical_chirp_direction (m:ℝ) (B:Model→L[ℝ]Model→L[ℝ]ℝ)
    (symmetric:∀u v,B u v=B v u) (e:Model≃L[ℝ]Model) (f:SchwartzMap Model ℂ) (x v:Model) :
    let T:=physicalSchwartzTransport m 0 B e (0:Model)
    let phase:=physicalSchwartzChirp m 0 B x
    fderiv ℝ (T f:Model→ℂ) x v =
      phase*(fderiv ℝ (f:Model→ℂ) (e x) (e v)+Complex.I*(m:ℂ)*(B x v:ℂ)*f (e x)) := by
  intro T phase
  have qb:HasFDerivAt (fun y:Model↦B y y) (B x+B.flip x) x := by
    convert! B.hasFDerivAt.clm_apply (hasFDerivAt_id x) using 1
  have flip:B.flip x=B x:=ContinuousLinearMap.ext (fun v↦symmetric v x)
  have half:HasFDerivAt (fun y↦(1/2:ℝ)*B y y) (B x) x := by
    convert (qb.const_smul (1/2:ℝ)) using 1
    rw [flip,←two_smul ℝ (B x),smul_smul]
    norm_num
  let C:Model→L[ℝ]ℂ:=Complex.ofRealCLM.comp (B x)
  have hφ:HasFDerivAt (physicalSchwartzChirp m 0 B) (phase • ((Complex.I*(m:ℂ)) • C)) x := by
    have hh:HasFDerivAt (fun y:Model↦(((1/2:ℝ)*B y y:ℝ):ℂ)) C x :=
      Complex.ofRealCLM.hasFDerivAt.comp x half
    convert (hh.const_smul (Complex.I*(m:ℂ))).cexp using 1
    · funext y
      simp [physicalSchwartzChirp,physicalRealPhase,smul_eq_mul];push_cast;ring
    · simp [physicalSchwartzChirp,physicalRealPhase,phase,smul_eq_mul];push_cast;ring
  have composed:HasFDerivAt (fun y:Model↦f (e y))
      ((fderiv ℝ (f:Model→ℂ) (e x)).comp e.toContinuousLinearMap) x :=
    (((f.smooth 1).differentiable (by simp)).differentiableAt.hasFDerivAt).comp x e.toContinuousLinearMap.hasFDerivAt
  have eq:(T f:Model→ℂ)=fun y↦physicalSchwartzChirp m 0 B y*f (e y):=by
    funext y;simp only [T,physicalSchwartzTransport_apply,sub_zero]
  rw [eq]
  change fderiv ℝ (physicalSchwartzChirp m 0 B * fun y ↦ f (e y)) x v = _
  rw [(hφ.mul composed).fderiv]
  simp [C,phase,ContinuousLinearMap.comp_apply,smul_eq_mul];ring

private theorem physical_coordinate_expand (L:Model→L[ℝ]ℂ) (x:Model) :
    L x=∑i,(x i:ℂ)*L (axisₛ i) := by
  let b:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h:=congrArg L (b.sum_repr x)
  simpa [b,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,map_sum,
    map_smul,Complex.real_smul] using h.symm

private theorem physical_weighted_dot (S:Matrix (Fin n) (Fin n) ℝ) (v:Fin n→ℂ)
    (r:ℝ) (e:Model≃L[ℝ]Model) (read:∀u,e u=r • Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) S u)
    (L:Model→L[ℝ]ℂ) :
    ∑i,v i*L (e (axisₛ i))=(r:ℂ)*∑k,((S.map Complex.ofRealHom)*ᵥv) k*L (axisₛ k) := by
  have basis (i k:Fin n):(e (axisₛ i)) k=r*S k i := by
    rw [read]
    change r*(S *ᵥ (Pi.single i 1)) k=_
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  simp_rw [physical_coordinate_expand L (e (axisₛ _)),basis,Complex.ofReal_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  have cast (s:ℝ):Complex.ofRealHom s=(s:ℂ):=rfl
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,cast,Finset.sum_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem physical_mark_symmetric (H:Matrix (Fin n) (Fin n) ℂ)
    (symm:H.transpose=H) (part:ℂ→L[ℝ]ℝ) (u v:Model) :
    markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part u v=
      markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part v u := by
  apply congrArg part
  exact materialPhaseBilinear_symmetric H symm _ _

private theorem physical_whitening_inner (H:Matrix (Fin n) (Fin n) ℂ)
    (symm:H.transpose=H) (m:ℝ) (e:Model≃L[ℝ]Model)
    (mass:∀v,‖e v‖^2=(2*m)*markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM v v) (u v:Model) :
    inner ℝ (e u) (e v)=(2*m)*markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u v := by
  have h:=mass (u+v)
  simp only [map_add,ContinuousLinearMap.add_apply,←real_inner_self_eq_norm_sq,
    inner_add_left,inner_add_right] at h
  have hu:=mass u
  have hv:=mass v
  rw [←real_inner_self_eq_norm_sq] at hu hv
  rw [real_inner_comm (e u) (e v),physical_mark_symmetric H symm Complex.imCLM v u] at h
  linarith only [hu,hv,h]

private theorem physical_weighted_position (H:Matrix (Fin n) (Fin n) ℂ)
    (symmetric:H.transpose=H) (m:ℝ) (e:Model≃L[ℝ]Model)
    (S:Matrix (Fin n) (Fin n) ℝ) (read:∀u,e u=Real.sqrt (2*m) • Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) S u)
    (energy:∀v,‖e v‖^2=(2*m)*markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM v v)
    (v:Fin n→ℂ) (x:Model) :
    (Real.sqrt (2*m):ℂ)*(∑k,((S.map Complex.ofRealHom)*ᵥv) k*((e x k:ℝ):ℂ)) =
      (2*(m:ℂ))*(∑i,v i*((markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM x (axisₛ i):ℝ):ℂ)) := by
  let eval:Model→L[ℝ]ℂ:=Complex.ofRealCLM.comp (innerSL ℝ (e x))
  have col (i:Fin n):eval (axisₛ i)=((e x i:ℝ):ℂ):=by
    simp [eval,ContinuousLinearMap.comp_apply,EuclideanSpace.inner_single_right]
  have pair (i:Fin n):eval (e (axisₛ i))=
      2*(m:ℂ)*((markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM x (axisₛ i):ℝ):ℂ):=by
    change ((inner ℝ (e x) (e (axisₛ i)):ℝ):ℂ)=_
    rw [physical_whitening_inner H symmetric m e energy];push_cast;ring
  have sum:=physical_weighted_dot S v (Real.sqrt (2*m)) e read eval
  simp only [col,pair] at sum
  rw [←sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _↦by ring)

private theorem physical_column_read (H:Matrix (Fin n) (Fin n) ℂ) (symm:H.transpose=H)
    (X F:Matrix (Fin n) (Fin 2) ℂ) (matched:H*X=F) (j:Fin 2) (x:Model) :
    let B:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    let Q:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    ∑i,F i j*(x i:ℂ)=
      (∑k,X k j*(B x (axisₛ k):ℂ))+Complex.I*(∑k,X k j*(Q x (axisₛ k):ℂ)) := by
  intro B Q
  have hval (k:Fin n):((B x (axisₛ k):ℝ):ℂ)+Complex.I*((Q x (axisₛ k):ℝ):ℂ)=
      ∑i,(x i:ℂ)*H i k := by
    rw [show B x (axisₛ k)=(materialPhaseBilinear H (WithLp.ofLp x) (Pi.single k 1)).re from rfl,
      show Q x (axisₛ k)=(materialPhaseBilinear H (WithLp.ofLp x) (Pi.single k 1)).im from rfl,
      mul_comm Complex.I,Complex.re_add_im,materialPhaseBilinear_apply]
    have delta (i:Fin n): Complex.ofReal (if i=k then (1:ℝ) else 0)=(if i=k then (1:ℂ) else 0) := by
      by_cases h:i=k <;> simp [h]
    simp [Matrix.mulVec,dotProduct,Pi.single_apply,delta,mul_ite]
  rw [←matched,Finset.mul_sum,←Finset.sum_add_distrib]
  simp_rw [show ∀ k:Fin n,X k j*(B x (axisₛ k):ℂ)+Complex.I*(X k j*(Q x (axisₛ k):ℂ))=
      X k j*((B x (axisₛ k):ℂ)+Complex.I*(Q x (axisₛ k):ℂ)) from fun _↦by ring,
    hval,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _↦Finset.sum_congr rfl (fun _ _↦by ring))

private theorem physical_row_value (m:ℝ) (a:Fin n→ℂ) (f:SchwartzMap Model ℂ) (x:Model) (up:Bool) :
    let b:=fun i↦if up then conj (a i) else a i
    let sign:ℂ:=if up then -1 else 1
    physicalSchwartzRow m a up f x=(Real.sqrt (2*m):ℂ)*
      ((∑i,b i*(x i:ℂ))*f x/2 + sign*(∑i,b i*fderiv ℝ (f:Model→ℂ) x (axisₛ i))) := by
  intro b sign
  have mulX (i:Fin n) : (SchwartzMap.smulLeftCLM ℂ (fun z:Model↦(z i:ℂ)/2) f) x =
      ((x i:ℂ)/2)*f x := physicalGaussianHalfCoordinate_apply i f x
  have ld (i:Fin n):lineDerivOpCLM ℂ (SchwartzMap Model ℂ) (axisₛ i) f = ∂_{axisₛ i} f := rfl
  cases up <;>
    simp only [physicalSchwartzRow,b,sign,ite_false,ite_true,Bool.false_eq_true,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply,SchwartzMap.sum_apply,SchwartzMap.smul_apply,SchwartzMap.add_apply,
      SchwartzMap.sub_apply,smul_eq_mul,ld,SchwartzMap.lineDerivOp_apply_eq_fderiv,
      mulX]
  all_goals
    congr 1
    simp only [Finset.sum_mul,div_eq_mul_inv,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Conjugate the annihilation and creation operators on the same physical
Schwartz field. The term linear in the offset uses the actual covector column
through the graph equation H X = F. -/
theorem measured_whitened_rows
    (H:Matrix (Fin n) (Fin n) ℂ) (symm:H.transpose=H)
    (X F:Matrix (Fin n) (Fin 2) ℂ) (matched:H*X=F)
    (m:ℝ) (e:Model≃L[ℝ]Model) (S:Matrix (Fin n) (Fin n) ℝ)
    (read:∀u,e u=Real.sqrt (2*m) • Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) S u)
    (energy:∀u,‖e u‖^2=(2*m)*markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u)
    (j:Fin 2) (f:SchwartzMap Model ℂ) (x:Model) :
    let U:=S.map Complex.ofRealHom*X
    let B:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    let T:=physicalSchwartzTransport m 0 B e (0:Model)
    T (physicalSchwartzRow m (U.col j) false f) x=measuredSignedRow m (X.col j) (F.col j) (T f) x ∧
    T (physicalSchwartzRow m (U.col j) true f) x= -measuredSignedRow m (fun i↦conj (X i j))
      (fun i↦conj (F i j)) (T f) x := by
  intro U B T
  let Q:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  let R:=Real.sqrt (2*m)
  let phase:=physicalSchwartzChirp m 0 B x
  let atX:=f (e x)
  let Du:=fun i↦fderiv ℝ (f:Model→ℂ) (e x) (axisₛ i)
  let Dt:=fun i↦fderiv ℝ (T f:Model→ℂ) x (axisₛ i)
  let sum (a b:Fin n→ℂ):ℂ:=∑i,a i*b i
  let y₀:=fun i:Fin n↦(x i:ℂ)
  let y₁:=fun i:Fin n↦(e x i:ℂ)
  let qr:=fun i:Fin n↦(B x (axisₛ i):ℂ)
  let qi:=fun i:Fin n↦(Q x (axisₛ i):ℂ)
  let a:=X.col j
  let c:=F.col j
  let b:=U.col j
  have transform (v:Fin n→ℂ):sum v Dt =
      phase*((R:ℂ)*sum ((S.map Complex.ofRealHom)*ᵥv) Du+
        Complex.I*(m:ℂ)*sum v qr*atX) := by
    have deriv:=fun i:Fin n↦physical_chirp_direction m B (physical_mark_symmetric H symm _) e f x (axisₛ i)
    have expanded:sum v Dt=phase*( (∑i,v i*fderiv ℝ (f:Model→ℂ) (e x) (e (axisₛ i)))+
        Complex.I*(m:ℂ)*sum v qr*atX) := by
      dsimp only [sum,Dt,atX,phase,qr,T]
      simp_rw [deriv]
      simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [expanded,physical_weighted_dot S v R e read]
  have mulY (v:Fin n→ℂ):
      (R:ℂ)*sum ((S.map Complex.ofRealHom)*ᵥv) y₁ = 2*(m:ℂ)*sum v qi :=
    physical_weighted_position H symm m e S read energy v x
  have normal:sum c y₀=sum a qr+Complex.I*sum a qi:=physical_column_read H symm X F matched j x
  let starVec:=fun v:Fin n→ℂ↦fun i↦conj (v i)
  have starReal (v:Fin n→ℂ) (v₀:Fin n→ℝ):
      conj (sum v (fun i↦(v₀ i:ℂ)))=sum (starVec v) (fun i↦(v₀ i:ℂ)):=by
    simp [sum,starVec,map_sum]
  have conjugate:sum (starVec c) y₀=sum (starVec a) qr-Complex.I*sum (starVec a) qi:=by
    have v:=congrArg (starRingEnd ℂ) normal
    change conj (sum c y₀)=_ at v
    simpa only [map_add,map_mul,Complex.conj_I,y₀,qr,qi,starReal,neg_mul,sub_eq_add_neg] using v
  have mb:(S.map Complex.ofRealHom)*ᵥa=b:=rfl
  have mc:(S.map Complex.ofRealHom)*ᵥ(starVec a)=starVec b := by
    ext i;simp [starVec,a,b,U,Matrix.col,Matrix.mulVec,Matrix.mul_apply,dotProduct,map_sum,mul_comm]
  have s₀:=transform a
  have s₁:=transform (starVec a)
  have m₀:=mulY a
  have m₁:=mulY (starVec a)
  rw [mb] at s₀ m₀
  rw [mc] at s₁ m₁
  have restored:T f x=phase*atX:=by simp [T,phase,atX,physicalSchwartzTransport_apply]
  constructor
  · rw [physicalSchwartzTransport_apply,sub_zero,physical_row_value]
    change phase*((R:ℂ)*(sum b y₁*atX/2+1*sum b Du))=
      sum a Dt-Complex.I*(m:ℂ)*sum c y₀*(T f x)
    rw [restored,s₀,normal]
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) (phase*atX/2)*m₀
  · rw [physicalSchwartzTransport_apply,sub_zero,physical_row_value]
    change phase*((R:ℂ)*(sum (starVec b) y₁*atX/2+-1*sum (starVec b) Du))=
      -(sum (starVec a) Dt-Complex.I*(m:ℂ)*sum (starVec c) y₀*(T f x))
    rw [restored,s₁,conjugate]
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) (phase*atX/2)*m₁


#print axioms measured_whitened_rows
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
