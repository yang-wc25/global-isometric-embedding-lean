import CriticalEmbedding.Endpoint.WhitenedPrimaryCutoff
import CriticalEmbedding.Endpoint.NativeAngularGround

/-!
# Positive primary coefficients at a physical receiver

The transport column lives in the physical cotangent coordinates. Its
tangential and normal lifts live in the ambient space. Every slow inverse,
connection and frame is evaluated at the receiver. A finite polynomial
menu with that receiver held as a material argument is evaluated on the
diagonal to obtain the actual field. Taylor expansion in the receiver
produces a frozen finite polynomial and the separate physical remainder.
-/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Matrix MvPolynomial Manifold Bundle Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Correction.Phase1
open scoped BigOperators ContDiff Topology Matrix ComplexOrder MatrixOrder Classical
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance nppmChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance nppmChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))
set_option maxHeartbeats 1500000

variable {n : ℕ}
local notation "X₀" => E n
local notation "Y₀" => E (criticalDim n)
local notation "I₀" => Fin n
local notation "A₀" => Fin (criticalDim n)
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ
local notation "Pol₀" => MvPolynomial (Fin n) ℂ
local notation "Col₀" => Fin n → MvPolynomial (Fin n) ℂ

section PhysicalPolynomial

/-- Evaluate over the fixed coordinate box, including the constant
monomial and the case of no coordinate directions. -/
theorem eval_physical_box («D» : ℕ) (f : Pol₀) (degree : f.totalDegree≤«D») (y : Fin n → ℂ) :
    eval y f=∑ b : Fin n → Fin («D»+1),f.coeff (boundedMomentExponent «D» b)*∏ i,y i^(b i).val := by
  classical
  let e := boundedMomentExponent (σ:=Fin n) «D»
  let box := Finset.univ.image e
  let read (a : Fin n →₀ ℕ) := f.coeff a*∏ i,y i^a i
  have sub : f.support⊆box := by
    intro a ha
    let b (i : Fin n) : Fin («D»+1) := ⟨a i,Nat.lt_succ_of_le
      ((monomial_le_degreeOf i ha).trans ((degreeOf_le_totalDegree f i).trans degree))⟩
    exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,Finsupp.ext fun i => boundedMomentExponent_apply «D» b i⟩
  calc
    _ = ∑ a∈f.support,read a := eval_eq' _ _
    _ = ∑ a∈box,read a := Finset.sum_subset sub (fun a _ off => by
      dsimp only [read]; rw [notMem_support_iff.mp off,zero_mul])
    _ = _ := by
      rw [Finset.sum_image (fun a _ b _ h => boundedMomentExponent_injective «D» h)]
      simp only [read,e,boundedMomentExponent_apply]

/-- Real linear changes are substituted in the polynomial itself. Thus the
monomial coordinate directions below are fixed even when W varies with the
material point. -/
def physicalVariable (A : Matrix I₀ I₀ ℝ) (i : Fin n) : Pol₀ :=
  ∑ l,C (A i l:ℂ)*X l

def rebasePolynomial («D» : ℕ) (A : Matrix I₀ I₀ ℝ) (f : Pol₀) : Pol₀ :=
  ∑ b : Fin n → Fin («D»+1),C (f.coeff (boundedMomentExponent «D» b))*
    ∏ i,(physicalVariable A i)^(b i).val

theorem rebasePolynomial_eval («D» : ℕ) (A : Matrix I₀ I₀ ℝ) (f : Pol₀) (degree : f.totalDegree≤«D»)
    (x : X₀) :
    eval (fun i => (x i:ℂ)) (rebasePolynomial «D» A f) =
      eval (fun i => ∑ l,(A i l:ℂ)*(x l:ℂ)) f := by
  rw [eval_physical_box «D» f degree]
  simp only [rebasePolynomial,physicalVariable,map_sum,map_prod,map_pow,map_mul,eval_C,eval_X]

theorem rebasePolynomial_degree («D» : ℕ) (A : Matrix I₀ I₀ ℝ) (f : Pol₀) :
    (rebasePolynomial «D» A f).totalDegree≤n*«D» := by
  have lin (i : Fin n) : (physicalVariable A i).totalDegree≤1 := by
    apply totalDegree_finsetSum_le
    intro l _
    exact (totalDegree_mul _ _).trans (by simp [totalDegree_C,totalDegree_X])
  apply totalDegree_finsetSum_le
  intro b _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd Finset.univ _).trans
  calc
    _ ≤ ∑ _i : Fin n,«D» := by
      apply Finset.sum_le_sum
      intro i _
      exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (lin i)).trans
        (by simpa only [Nat.mul_one] using (Nat.le_of_lt_succ (b i).isLt)))
    _ = _ := by simp [Nat.mul_comm]

private theorem smoothPolyC {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {O : Set Z}
    {f : Z → ℂ} (reg : ContDiffOn ℝ ∞ f O) :
    SmoothCoefficientsOn («ι»:=Fin n) O (fun z => C (f z)) := by
  intro m
  by_cases zero : m=0
  · subst m
    simpa using reg
  · simpa [coeff_C,zero,Ne.symm zero] using (contDiffOn_const (s:=O) (c:=(0:ℂ)) : ContDiffOn ℝ ∞ _ O)

theorem rebasePolynomial_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (O : Set Z)
    («D» : ℕ) (A : Z → Matrix I₀ I₀ ℝ) (f : Z → Pol₀)
    (reg : ∀ i l,ContDiffOn ℝ ∞ (fun z => A z i l) O) (sf : SmoothCoefficientsOn O f) :
    SmoothCoefficientsOn O (fun z => rebasePolynomial «D» (A z) (f z)) := by
  have variableSmooth (i : Fin n) : SmoothCoefficientsOn O (fun z => physicalVariable (A z) i) :=
    SmoothCoefficientsOn.sum Finset.univ _ (fun l _ =>
      (smoothPolyC (Complex.ofRealCLM.contDiff.comp_contDiffOn (reg i l))).mul (SmoothCoefficientsOn.const _))
  apply SmoothCoefficientsOn.sum Finset.univ
  intro b _
  apply (smoothPolyC (sf (boundedMomentExponent «D» b))).mul
  have prod (T : Finset (Fin n)) : SmoothCoefficientsOn O (fun z => ∏ i∈T,(physicalVariable (A z) i)^(b i).val) := by
    induction T using Finset.induction_on with
    | empty => simpa using SmoothCoefficientsOn.const (Ω:=O) (1:Pol₀)
    | insert i T off ih => simpa only [Finset.prod_insert off] using ((variableSmooth i).pow (b i).val).mul ih
  exact prod Finset.univ

def normalizedPhysicalMatrix (H : Matrix I₀ I₀ ℂ) : Matrix I₀ I₀ ℝ :=
  Real.sqrt 2 • nativeRoot H

theorem normalizedPhysicalMatrix_read (H : Matrix I₀ I₀ ℂ) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (x : X₀) (i : Fin n) :
    ∑ l,((normalizedPhysicalMatrix H i l:ℝ):ℂ)*(x l:ℂ)=((Real.sqrt 2 • physicalCoframe H hs hp x) i:ℂ) := by
  have coords := congrFun (physicalCoframe_apply H hs hp x) i
  change (physicalCoframe H hs hp x) i=∑ l,nativeRoot H i l*x l at coords
  have eq : ∑ l,normalizedPhysicalMatrix H i l*x l=(Real.sqrt 2)*((physicalCoframe H hs hp x) i) := by
    rw [coords,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
  exact_mod_cast eq

theorem eval_rebased_original_offset («D» : ℕ) (H : Matrix I₀ I₀ ℂ) (hs : H.transpose=H)
    (hp : (phaseImaginaryWeight H).PosDef) (z x : X₀) (d : ℝ) (f : Pol₀) (degree : f.totalDegree≤«D») :
    let W := physicalCoframe H hs hp
    eval (fun i => (primaryOffset z d x i:ℂ)) (rebasePolynomial «D» (normalizedPhysicalMatrix H) f) =
      eval (fun i => (primaryNormalized 1 (W z) d (W x) i:ℂ)) f := by
  intro W
  rw [rebasePolynomial_eval «D» _ f degree]
  have eq : primaryNormalized 1 (W z) d (W x)=Real.sqrt 2 • W (primaryOffset z d x) := by
    simp only [primaryNormalized,primaryOffset,mul_one,map_sub,map_smul,smul_smul,div_eq_mul_inv]
  rw [eq]
  exact congrArg (fun q => eval q f) (funext (normalizedPhysicalMatrix_read H hs hp (primaryOffset z d x)))

/-- Grade in the actual descending transport list, independent of the later
physical width. -/
def positiveGrade {α : Type*} (vs : List α) (i : Fin vs.length) : ℕ := vs.length-1-i.val

theorem waveValue_fin {α : Type*} (vs : List α) (t : ℂ) (f : α → ℂ) :
    waveValue t f vs=∑ i : Fin vs.length,t^(positiveGrade vs i)*f (vs.get i) := by
  induction vs with
  | nil => simp [waveValue]
  | cons a vs ih =>
    rw [waveValue, ih, smul_eq_mul]
    have hsum : (∑ i : Fin (a::vs).length, t^(positiveGrade (a::vs) i)*f ((a::vs).get i)) =
        t^(positiveGrade (a::vs) 0)*f a + ∑ i : Fin vs.length, t^(positiveGrade (a::vs) i.succ)*f (vs.get i) :=
      Fin.sum_univ_succ (fun i : Fin (a::vs).length => t^(positiveGrade (a::vs) i)*f ((a::vs).get i))
    rw [hsum]
    have head : positiveGrade (a::vs) 0=vs.length := by simp [positiveGrade]
    rw [head]
    apply congrArg (fun tail => t^vs.length*f a+tail)
    apply Finset.sum_congr rfl
    intro i _
    have grade : positiveGrade (a::vs) i.succ=positiveGrade vs i := by
      simp only [positiveGrade,List.length_cons,Fin.val_succ]; omega
    rw [grade]

/-- The actual b-normalized coefficient in every list slot. This is a
literal scalar multiple of the original polynomial, for every order. -/
theorem normalizeHistory_get (b : ℂ) (vs : List Col₀) :
    ∀ i : Fin vs.length,(normalizeHistory b vs).get ⟨i.val,by simpa [normalizeHistory_length] using i.isLt⟩=
      b^(positiveGrade vs i) • vs.get i := by
  induction vs with
  | nil => intro i; exact Fin.elim0 i
  | cons a vs ih =>
    intro i
    refine Fin.cases ?_ (fun q => ?_) i
    · simp [normalizeHistory,positiveGrade]
    · have grade : positiveGrade (a::vs) q.succ=positiveGrade vs q := by simp only [positiveGrade,List.length_cons,Fin.val_succ]; omega
      rw [grade]
      exact ih q

end PhysicalPolynomial

section AmbientReconstruction

variable {S τ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [Fintype τ] {k : ℕ}
local notation "N₀" => E k
local notation "eY" => EuclideanSpace.basisFun A₀ ℝ

/-- Pull an ambient coordinate back through the very normal synthesis
operator used in the reconstruction. The dual pairing is real. -/
def ambientStressRow (basis : Basis τ ℝ S) (N : StrongDual ℝ S →L[ℝ] Y₀) (a : A₀) : S :=
  ∑ t,(N (basis.coord t).toContinuousLinearMap a) • basis t

theorem ambientStressRow_read (basis : Basis τ ℝ S) (N : StrongDual ℝ S →L[ℝ] Y₀)
    (a : A₀) (T : StrongDual ℝ S) :
    T (ambientStressRow basis N a) = N T a := by
  have dual : T=∑ t,T (basis t) • (basis.coord t).toContinuousLinearMap := by
    ext w
    have expanded := congrArg (fun v => T v) (basis.sum_repr w).symm
    have h : T w = ∑ t, (basis.repr w t) * T (basis t) := by
      simpa only [map_sum,map_smul,smul_eq_mul] using expanded
    simpa [ContinuousLinearMap.sum_apply,Basis.coord_apply,mul_comm] using h
  calc
    _ = ∑ t,T (basis t)*(N (basis.coord t).toContinuousLinearMap a) := by
      simp [ambientStressRow,map_sum,map_smul,mul_comm]
    _ = (N (∑ t,T (basis t) • (basis.coord t).toContinuousLinearMap)) a := by
      simp [map_sum,map_smul,Finset.sum_apply]
    _ = _ := congrArg (fun v => N v a) dual.symm

def nativeAmbientRows (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀) (x : X₀) (a : A₀) : S :=
  ambientStressRow basis (normalSynthesisMap j μ G frame strength x) a

def tangentialReceiver (μ : ℝ) (G : X₀ → Y₀) (x : X₀) (a : A₀) (i : I₀) : ℝ :=
  freeGramRightInverse (fderiv ℝ G x) (μ • e₀ i) a

/-- The true moving Riesz inverse can be read by one genuine stress on each
ambient output coordinate. The same formula works for either quadrature. -/
theorem reconstructedPosition_channel (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (c : X₀ → I₀ → ℂ) (im : Bool) (x : X₀) (a : A₀) :
    reconstructedPosition j μ G (covectorChannel im c) frame strength x a =
      channelRead im ((∑ i,(tangentialReceiver μ G x a i : ℂ)*c x i)+
        complexCovectorStress j G c x (nativeAmbientRows basis j μ G frame strength x a)) := by
  let T := homogeneousStress j G (covectorChannel im c) x
  let R := freeGramRightInverse (fderiv ℝ G x)
  let N := normalSynthesisMap j μ G frame strength x
  change (R (μ • covectorChannel im c x)+N T) a=_
  have tangent : R (μ • covectorChannel im c x) =
      ∑ i,channelRead im (c x i) • R (μ • e₀ i) := by
    unfold covectorChannel primaryRealCovector
    rw [Finset.smul_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_comm,map_smul]
  have normal : N T a=T (nativeAmbientRows basis j μ G frame strength x a) :=
    (ambientStressRow_read basis N a T).symm
  rw [tangent]
  change (∑ i,channelRead im (c x i) • R (μ • e₀ i)) a+N T a=_
  rw [normal,map_add,map_sum]
  cases im <;>
    simp [channelRead,T,Finset.sum_apply,complexCovectorStress_re,complexCovectorStress_im,
      tangentialReceiver,R,mul_comm]

/-- Genuine regularity of the reconstruction receivers on the material
guard. The inverse in the row is built from the original divided shape. -/
theorem nativeAmbientRows_smooth (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (O : Set X₀) (op : IsOpen O) (phys : PhysicalShapeRowSource μ α G frame strength O)
    (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x)) (hf : ContDiffOn ℝ ∞ frame O)
    (hs : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ) :
    (∀ a,ContDiffOn ℝ ∞ (fun x => nativeAmbientRows basis j μ G frame strength x a) O) ∧
    ∀ a i,ContDiffOn ℝ ∞ (fun x => tangentialReceiver μ G x a i) O := by
  let B := physicalMaterialShapeRow j μ G frame strength
  let R := fun x => metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (B x)
  have sg : ContDiffOn ℝ ∞ G O := fun x hx => (phys.regular x hx).contDiffWithinAt
  have sb : ContDiffOn ℝ ∞ B O := by
    apply physicalMaterialShapeRow_smooth j μ G frame strength
    intro i
    apply contDiffOn_infty.mpr
    intro d
    exact CriticalEmbedding.NewBatch09.contDiffOn_normalizedNormalShapeRow μ G _ op d
      (sg.of_le (by simp)) ((hf.clm_apply (hs.clm_apply contDiffOn_const)).of_le (by simp))
      (fun x hx => normal x hx _)
  have sr : ContDiffOn ℝ ∞ R O :=
    (contMDiffOn_metricRowRightInverse (fun _ => (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv)
      B contMDiffOn_const sb.contMDiffOn (fun _ _ _ ne => real_inner_self_pos.mpr ne) (phys.material_onto j)).contDiffOn
  let sharp := (InnerProductSpace.toDual ℝ N₀).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let πY (a : A₀) : Y₀ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : A₀ => ℝ) a
  constructor
  · intro a
    apply ContDiffOn.sum (s := Finset.univ)
    intro t _
    apply ContDiffOn.smul _ contDiffOn_const
    exact (πY a).contDiff.comp_contDiffOn (hf.clm_apply (hs.clm_apply
      (sharp.contDiff.comp_contDiffOn ((contDiffOn_const (c:=(basis.coord t).toContinuousLinearMap)).clm_comp sr))))
  · intro a i
    have df := sg.fderiv_of_isOpen op (m:=∞) (by simp)
    have gram := (freeGramRightInverse_contMDiffOn (fderiv ℝ G) df.contMDiffOn imm).contDiffOn
    exact (πY a).contDiff.comp_contDiffOn (gram.clm_apply (contDiffOn_const (c:=μ • e₀ i)))

/-- Polynomial row over the whitened variables with the actual coefficients
of the receiving point. The quadratic-width row includes both the
connection and the tangential reconstruction. -/
def receiverPolynomial (T : PrimaryStressArrays n A₀) (H : Matrix I₀ I₀ ℂ)
    (tan : X₀ → A₀ → I₀ → ℝ) (x : X₀) (a : A₀) (f : Col₀) : Fin 3 → Pol₀ :=
  ![C Complex.I * ∑ i,C (T.carrier x a i)*f i,
    ∑ l,∑ i,C (directionChange (nativeRoot H) (fun t => T.direction t x) l a i)*
      envelopeRow 1 (whitenedHessian H) l (f i),
    ∑ i,C (T.connection x a i+(tan x a i:ℂ))*f i]

theorem receiverPolynomial_eval (T : PrimaryStressArrays n A₀) (H : Matrix I₀ I₀ ℂ)
    (tan : X₀ → A₀ → I₀ → ℝ) (x : X₀) (a : A₀) (f : Col₀) (y : I₀ → ℂ) (t : ℂ) :
    (∑ l : Fin 3,t^l.val*eval y (receiverPolynomial T H tan x a f l)) =
       (∑ i,(tan x a i:ℂ)*(t^2*eval y (f i)))+
       ((Complex.I*(T.carrier x *ᵥ fun i => eval y (f i)) a+
         t*∑ l,(directionChange (nativeRoot H) (fun q => T.direction q x) l *ᵥ
           (fun i => eval y (envelopeRow 1 (whitenedHessian H) l (f i)))) a)+
         t^2*(T.connection x *ᵥ fun i => eval y (f i)) a) := by
  rw [Fin.sum_univ_three]
  change t^0*eval y (C Complex.I * ∑ i,C (T.carrier x a i)*f i)+
    t^1*eval y (∑ l,∑ i,C (directionChange (nativeRoot H) (fun q => T.direction q x) l a i)*
      envelopeRow 1 (whitenedHessian H) l (f i))+t^2*eval y (∑ i,C (T.connection x a i+(tan x a i:ℂ))*f i)=_
  simp only [pow_zero,pow_one,one_mul,map_sum,map_mul,eval_C,
    Matrix.mulVec,dotProduct,add_mul,Finset.sum_add_distrib]
  simp only [mul_add,Finset.mul_sum]
  ring_nf

theorem receiverPolynomial_degree (T : PrimaryStressArrays n A₀) (H : Matrix I₀ I₀ ℂ)
    (tan : X₀ → A₀ → I₀ → ℝ) (x : X₀) (a : A₀) («D» : ℕ) (f : Col₀)
    (degree : ∀ i,(f i).totalDegree≤«D») (s : Fin 3) :
    (receiverPolynomial T H tan x a f s).totalDegree≤«D»+1 := by
  have row (b : I₀ → ℂ) (p : Col₀) (k : ℕ) (bound : ∀ i,(p i).totalDegree≤k) :
      (∑ i,C (b i)*p i).totalDegree≤k :=
    totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,zero_add] using bound i)
  fin_cases s
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact (row _ _ _ degree).trans (Nat.le_succ _))
  · change (∑ l,∑ i,C (directionChange (nativeRoot H) (fun t => T.direction t x) l a i)*
      envelopeRow 1 (whitenedHessian H) l (f i)).totalDegree ≤ «D» + 1
    apply totalDegree_finsetSum_le
    intro l _
    exact row _ _ _ (fun i => envelopeRow_degree 1 _ l (degree i))
  · exact (row _ _ _ degree).trans (Nat.le_succ _)

def nativeReceiverPolynomial (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Matrix I₀ I₀ ℂ) (ξ : StrongDual ℝ X₀) (x : X₀) (a : A₀) (f : Col₀) (s : Fin 3) : Pol₀ :=
  receiverPolynomial (physicalStressArrays j G (nativeAmbientRows basis j μ G frame strength) ξ)
    H (tangentialReceiver μ G) x a f s

/-- Exact reading at the moving observer before the slow factors are
expanded at the source center. The degree-zero, one-derivative and
quadratic rows share a single phase and a single transport history. -/
theorem nativeReceiver_position (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Matrix I₀ I₀ ℂ) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X₀) (z x : X₀) (d : ℝ) (hd : 0<d) (vs : List Col₀) (im : Bool) (a : A₀) :
    let W := physicalCoframe H hs hp
    let Y := fun i => (primaryNormalized 1 (W z) d (W x) i:ℂ)
    reconstructedPosition j μ G (covectorChannel im (pulledPrimary H hs hp ξ z d vs)) frame strength x a =
      channelRead im ((d:ℂ)^2*primaryCarrier H ξ z d x*
        (∑ u : Fin vs.length, ∑ s : Fin 3,(d:ℂ)^(positiveGrade vs u+s.val)*
          eval Y (nativeReceiverPolynomial basis j μ G frame strength H ξ x a (vs.get u) s))) := by
  intro W Y
  let rows := nativeAmbientRows basis j μ G frame strength
  let c := pulledPrimary H hs hp ξ z d vs
  let T := physicalStressArrays j G rows ξ
  let t := (d:ℂ)
  let phase := primaryCarrier H ξ z d x
  have obs : primaryObserver 1 (W z) d (primaryNormalized 1 (W z) d (W x))=W x :=
    primaryObserver_normalized 1 (W z) d zero_lt_one hd (W x)
  have stress := finite_whitened_original_trace j G rows H hs hp ξ z x d hd vs a
  rw [reconstructedPosition_channel basis j μ G frame strength]
  apply congrArg (channelRead im)
  change complexCovectorStress j G (pulledPrimary H hs hp ξ z d vs) x
    (nativeAmbientRows basis j μ G frame strength x a) = _ at stress
  rw [stress]
  simp_rw [pulledPrimary_scalar H hs hp ξ z d vs]
  simp only [waveValue_fin,pow_add]
  have row (f : Col₀) :
      (∑ s : Fin 3,t^s.val*eval Y (nativeReceiverPolynomial basis j μ G frame strength H ξ x a f s)) =
        (∑ i,(tangentialReceiver μ G x a i:ℂ)*(t^2*eval Y (f i)))+
        observedStress 1 d (whitenedHessian H) (W z) (primaryNormalized 1 (W z) d (W x))
          (sourceCoordinates W T.carrier) (sourceCoordinates W T.connection)
          (directionCoordinates W (nativeRoot H) T.direction) f a := by
    refine (receiverPolynomial_eval T H (tangentialReceiver μ G) x a f Y t).trans ?_
    unfold primaryObserver at obs
    simp only [observedStress,sourceCoordinates,directionCoordinates,obs,W.symm_apply_apply] <;> rfl
  have grouped (u : Fin vs.length) :
      (∑ s : Fin 3,t^(positiveGrade vs u)*t^s.val*
        eval Y (nativeReceiverPolynomial basis j μ G frame strength H ξ x a (vs.get u) s)) =
      t^(positiveGrade vs u)*((∑ i,(tangentialReceiver μ G x a i:ℂ)*(t^2*eval Y (vs.get u i)))+
        observedStress 1 d (whitenedHessian H) (W z) (primaryNormalized 1 (W z) d (W x))
          (sourceCoordinates W T.carrier) (sourceCoordinates W T.connection)
          (directionCoordinates W (nativeRoot H) T.direction) (vs.get u) a) := by
    rw [← row]
    simp only [Finset.mul_sum,mul_assoc]
  refine Eq.trans ?_ (congrArg (fun v : ℂ => (d:ℂ)^2*primaryCarrier H ξ z d x*v)
    (Finset.sum_congr (rfl : (Finset.univ : Finset (Fin vs.length)) = Finset.univ) (fun u _ => grouped u))).symm
  simp only [Finset.mul_sum,Finset.sum_mul,mul_add,Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro i _
    dsimp [primaryAmplitude,Y,t,phase,W]
    ring
  · rfl

end AmbientReconstruction

section FrozenTaylor

/-- One polynomial-valued slow row is Taylor-expanded coefficient by
coefficient at the native center. Its finite Cartesian box is fixed before
the observation. Even a coefficient vanishing at the center can contribute
a positive Taylor grade. -/
def frozenRow («D» k : ℕ) (P : X₀ → Pol₀) (z : X₀) : Pol₀ :=
  ∑ b : I₀ → Fin («D»+1),
    (∏ i : I₀,(X i : Pol₀)^(b i).val)*
      entryTaylor (fun x => (P x).coeff (boundedMomentExponent «D» b)) z k

theorem frozenRow_degree («D» k : ℕ) (P : X₀ → Pol₀) (z : X₀) :
    (frozenRow «D» k P z).totalDegree≤n*«D»+k := by
  apply totalDegree_finsetSum_le
  intro b _
  apply (totalDegree_mul _ _).trans
  apply Nat.add_le_add _ (entryTaylor_degree ..)
  apply (totalDegree_finsetProd Finset.univ _).trans
  calc
    _ ≤ ∑ _i : I₀,«D» := by
      apply Finset.sum_le_sum
      intro i _
      exact (totalDegree_pow _ _).trans (by simpa [totalDegree_X] using Nat.le_of_lt_succ (b i).isLt)
    _ = _ := by simp [Nat.mul_comm]

theorem frozenRow_eval («D» k : ℕ) (P : X₀ → Pol₀) (z Y : X₀) :
    eval (fun i => (Y i:ℂ)) (frozenRow «D» k P z) =
      ∑ b : I₀ → Fin («D»+1),(∏ i,(Y i:ℂ)^(b i).val)*
        rayCoefficient (fun x => (P x).coeff (boundedMomentExponent «D» b)) z Y k := by
  simp only [frozenRow,map_sum,map_mul,map_prod,map_pow,eval_X,entryTaylor_eval,rayCoefficient,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]

def frozenRead (q «D» : ℕ) (P : X₀ → Pol₀) (z Y : X₀) (d : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (q+1),(d:ℂ)^k*eval (fun i => (Y i:ℂ)) (frozenRow «D» k P z)

theorem frozenRead_eq_taylor (q «D» : ℕ) (P : X₀ → Pol₀) (z Y : X₀) (d : ℝ) :
    frozenRead q «D» P z Y d =
      ∑ b : I₀ → Fin («D»+1),(∏ i,(Y i:ℂ)^(b i).val)*
        frechetTaylor (fun x => (P x).coeff (boundedMomentExponent «D» b)) q z (d • Y) := by
  simp only [frozenRead,frozenRow_eval,frechetTaylor_eq_ray,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Uniform local slow reconstruction price on a compact buffer. Every
derivative comes from the actual row. The multiplier is kept in the true
offset variable and has no upper support radius. -/
theorem exists_frozenRead_error {I : Type*} [Fintype I]
    (q «D» : ℕ) (P : I → X₀ → Pol₀) (O K : Set X₀) (op : IsOpen O) (compact : IsCompact K)
    (inside : K⊆O) (regular : ∀ i,SmoothCoefficientsOn O (P i))
    (degree : ∀ i, ∀ x∈K,(P i x).totalDegree≤«D») :
    ∃ C ≥ 0,∀ i z Y,∀ d : ℝ,0≤d →
      (∀ t∈Icc (0:ℝ) 1,z+t • (d • Y)∈K) →
      ‖eval (fun l => (Y l:ℂ)) (P i (z+d • Y))-frozenRead q «D» (P i) z Y d‖ ≤
        C*d^(q+1)*(1+‖Y‖)^(n*«D»+q+1) := by
  let read (v : I × (I₀ → Fin («D»+1))) (x : X₀) := (P v.1 x).coeff (boundedMomentExponent «D» v.2)
  have smooth (v) : ContDiffOn ℝ ∞ (read v) O := regular v.1 _
  obtain ⟨C,nonneg,price⟩ := exists_compact_coefficient_jet_price (fun _ : I × (I₀ → Fin («D»+1)) => K)
    (fun _ => compact) read (fun v x hx => (smooth v).contDiffAt (op.mem_nhds (inside hx))) 0 (q+1)
  let count := (Fintype.card (I₀ → Fin («D»+1)):ℝ)
  refine ⟨count*(C/(q.factorial:ℝ)),by dsimp [count]; positivity,?_⟩
  intro i z Y d hd track
  have hit : z+d • Y∈K := by simpa only [one_smul] using track 1 ⟨zero_le_one,le_rfl⟩
  let A := 1+‖Y‖
  have big : 1≤A := by dsimp [A]; linarith [norm_nonneg Y]
  have growth (b : I₀ → Fin («D»+1)) : ‖∏ l,(Y l:ℂ)^(b l).val‖≤A^(n*«D») := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _l : I₀,A^«D» := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro l _
        rw [norm_pow,Complex.norm_real]
        exact (pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le Y l).trans
          (by dsimp [A]; linarith)) _).trans (pow_le_pow_right₀ big (Nat.le_of_lt_succ (b l).isLt))
      _ = _ := by simp [← pow_mul,Nat.mul_comm]
  have tail (b : I₀ → Fin («D»+1)) :
      ‖read (i,b) (z+d • Y)-frechetTaylor (read (i,b)) q z (d • Y)‖≤
        (C/(q.factorial:ℝ))*d^(q+1)*A^(q+1) := by
    have estimate := norm_sub_frechetTaylor_le_of_contDiffAt (n:=q) z (d • Y) C
      (fun t ht => ((smooth (i,b)).contDiffAt (op.mem_nhds (inside (track t ht)))).of_le (by simp))
      (fun t ht => price (i,b) (q+1) le_rfl _ (track t ht))
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd,mul_pow] at estimate
    exact estimate.trans (by
      have y : ‖Y‖^(q+1)≤A^(q+1) := pow_le_pow_left₀ (norm_nonneg _) (by dsimp [A]; linarith) _
      calc
        _ = (C/(q.factorial:ℝ))*d^(q+1)*‖Y‖^(q+1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left y (by positivity))
  rw [eval_physical_box «D» _ (degree i _ hit),frozenRead_eq_taylor,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _b : I₀ → Fin («D»+1), A^(n*«D»)*((C/(q.factorial:ℝ))*d^(q+1)*A^(q+1)) := by
      apply Finset.sum_le_sum
      intro b _
      rw [mul_comm ((P i (z+d • Y)).coeff _),← mul_sub,norm_mul]
      exact mul_le_mul (growth b) (tail b) (norm_nonneg _) (pow_nonneg (zero_le_one.trans big) _)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count,A,Nat.add_assoc,pow_add,pow_one]; ring

/-- Smoothness of the polynomial in the receiver variable. The H and
the chosen transport column are fixed here only because this is the
receiver derivative. They are never differentiated as constants in a
material derivative. -/
theorem receiverPolynomial_smooth (T : PrimaryStressArrays n A₀) (H : Matrix I₀ I₀ ℂ)
    (tan : X₀ → A₀ → I₀ → ℝ) (O : Set X₀) (reg : T.Regular O)
    (st : ∀ a i,ContDiffOn ℝ ∞ (fun x => tan x a i) O) (a : A₀) (f : Col₀) (s : Fin 3) :
    SmoothCoefficientsOn O (fun x => receiverPolynomial T H tan x a f s) := by
  fin_cases s
  · exact (SmoothCoefficientsOn.const (C Complex.I)).mul
      (SmoothCoefficientsOn.sum Finset.univ _ fun i _ => (smoothPolyC (reg.1 a i)).mul (SmoothCoefficientsOn.const _))
  · change SmoothCoefficientsOn O (fun x => ∑ l,∑ i,
      C (directionChange (nativeRoot H) (fun t => T.direction t x) l a i)*
        envelopeRow 1 (whitenedHessian H) l (f i))
    apply SmoothCoefficientsOn.sum Finset.univ
    intro l _
    apply SmoothCoefficientsOn.sum Finset.univ
    intro i _
    apply (smoothPolyC _).mul (SmoothCoefficientsOn.const _)
    exact ContDiffOn.sum (s := Finset.univ) fun t _ => contDiffOn_const.mul (reg.2.2 t a i)
  · exact SmoothCoefficientsOn.sum Finset.univ _ fun i _ =>
      (smoothPolyC ((reg.2.1 a i).add (Complex.ofRealCLM.contDiff.comp_contDiffOn (st a i)))).mul
        (SmoothCoefficientsOn.const _)

end FrozenTaylor

section ActualMaterial

variable {S τ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [Fintype τ] {k : ℕ}
local notation "N₀" => E k
local notation:max "Terms" vs:arg => Fin (List.length vs) × Fin 3
local notation "eY" => EuclideanSpace.basisFun A₀ ℝ

/-- This early cap uses only the elected finite transport list. It also
works for lists without a supplied graded witness. -/
def electedDegree (vs : List Col₀) : ℕ :=
  ∑ u : Fin vs.length, ∑ i, (vs.get u i).totalDegree

theorem electedDegree_le (vs : List Col₀) (u : Fin vs.length) (i : I₀) :
    (vs.get u i).totalDegree≤electedDegree vs :=
  (Finset.single_le_sum (f:=fun j => (vs.get u j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f:=fun a : Fin vs.length => ∑ j,(vs.get a j).totalDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))

def ambientTermGrade (vs : List Col₀) (u : Terms vs) : ℕ := positiveGrade vs u.1+u.2.val

def physicalReceiverRow (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Matrix I₀ I₀ ℂ) (ξ : StrongDual ℝ X₀) (vs : List Col₀) (u : Terms vs) (a : A₀) (x : X₀) : Pol₀ :=
  rebasePolynomial (electedDegree vs+1) (normalizedPhysicalMatrix H)
    (nativeReceiverPolynomial basis j μ G frame strength H ξ x a (vs.get u.1) u.2)

theorem physicalReceiverRow_smooth (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Matrix I₀ I₀ ℂ) (ξ : StrongDual ℝ X₀) (vs : List Col₀) (O : Set X₀) (op : IsOpen O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (hs : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (u : Terms vs) (a : A₀) :
    SmoothCoefficientsOn O (physicalReceiverRow basis j μ G frame strength H ξ vs u a) := by
  have regular := nativeAmbientRows_smooth basis j μ α G frame strength O op phys imm hf hs normal
  have sg : ContDiffOn ℝ ∞ G O := fun x hx => (phys.regular x hx).contDiffWithinAt
  exact rebasePolynomial_smooth O (electedDegree vs + 1) (fun _ : X₀ => normalizedPhysicalMatrix H)
    (fun x => nativeReceiverPolynomial basis j μ G frame strength H ξ x a (vs.get u.1) u.2)
    (fun _ _ => contDiffOn_const)
    (receiverPolynomial_smooth (physicalStressArrays j G (nativeAmbientRows basis j μ G frame strength) ξ)
      H (tangentialReceiver μ G) O (physicalStressArrays_regular j G _ ξ O op sg imm regular.1)
      regular.2 a (vs.get u.1) u.2)

theorem physicalReceiverRow_position (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Matrix I₀ I₀ ℂ) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X₀) (vs : List Col₀) (z x : X₀) (d : ℝ) (hd : 0<d) (im : Bool) (a : A₀) :
    let Y := primaryOffset z d x
    reconstructedPosition j μ G (covectorChannel im (pulledPrimary H hs hp ξ z d vs)) frame strength x a =
      channelRead im ((d:ℂ)^2*primaryCarrier H ξ z d x*
        ∑ u : Terms vs,(d:ℂ)^(ambientTermGrade vs u)*
          eval (fun l => (Y l:ℂ)) (physicalReceiverRow basis j μ G frame strength H ξ vs u a x)) := by
  intro Y
  rw [nativeReceiver_position basis j μ G frame strength H hs hp ξ z x d hd vs im a,Fintype.sum_prod_type]
  apply congrArg (channelRead im)
  apply congrArg (fun v => (d:ℂ)^2*primaryCarrier H ξ z d x*v)
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro s _
  let p := nativeReceiverPolynomial basis j μ G frame strength H ξ x a (vs.get u) s
  have dp : p.totalDegree ≤ electedDegree vs + 1 :=
    receiverPolynomial_degree (physicalStressArrays j G (nativeAmbientRows basis j μ G frame strength) ξ)
      H (tangentialReceiver μ G) x a (electedDegree vs) (vs.get u) (electedDegree_le vs u) s
  exact congrArg (fun v : ℂ => (d:ℂ)^(positiveGrade vs u+s.val)*v)
    (eval_rebased_original_offset (electedDegree vs+1) H hs hp z x d p dp).symm

/-- Compact-domain receiver Taylor jets are taken at the true center.
The geometry used in the positive grades includes the actual connection,
Riesz inverse, tangent inverse, frame and strength. -/
theorem exists_nativeReceiver_taylor_price (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Matrix I₀ I₀ ℂ) (ξ : StrongDual ℝ X₀) (vs : List Col₀) (q : ℕ)
    (O K : Set X₀) (op : IsOpen O) (compact : IsCompact K) (inside : K⊆O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (hs : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ) :
    let «D» := n*(electedDegree vs+1)
    let P := physicalReceiverRow basis j μ G frame strength H ξ vs
    ∃ C≥0,∀ a z Y,∀ d∈Icc (0:ℝ) 1,(∀ t∈Icc (0:ℝ) 1,z+t • (d • Y)∈K) →
      ‖(∑ u : Terms vs,(d:ℂ)^ambientTermGrade vs u*eval (fun l => (Y l:ℂ)) (P u a (z+d • Y)))-
        (∑ u : Terms vs,(d:ℂ)^ambientTermGrade vs u*frozenRead q «D» (P u a) z Y d)‖≤
      C*d^(q+1)*(1+‖Y‖)^(n*«D»+q+1) := by
  intro «D» P
  let family (v : Terms vs × A₀) := P v.1 v.2
  have smooth (v) : SmoothCoefficientsOn O (family v) :=
    physicalReceiverRow_smooth basis j μ α G frame strength H ξ vs O op phys imm hf hs normal v.1 v.2
  obtain ⟨C,hC,paid⟩ := exists_frozenRead_error q «D» family O K op compact inside smooth
    (fun _ _ _ => rebasePolynomial_degree ..)
  refine ⟨(Fintype.card (Terms vs):ℝ)*C,by positivity,?_⟩
  intro a z Y d hd track
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _u : Terms vs,C*d^(q+1)*(1+‖Y‖)^(n*«D»+q+1) := by
      apply Finset.sum_le_sum
      intro u _
      rw [← mul_sub,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hd.1 hd.2)).trans (paid (u,a) z Y d hd.1 track)
    _ = _ := by simp [mul_assoc]

end ActualMaterial

section Menu

variable {I P : Type*} [Fintype I] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Each jet of the slow field is an additional primary grade. The
rectangular coefficient box of each Taylor polynomial is the same for
all receiver centers in the purchased window. -/
abbrev FrozenSlot (I : Type*) (n q E : ℕ) := (I × Fin (q+1)) × (Fin n → Fin (E+1))

def frozenGrade {q cap : ℕ} (grade : I → ℕ) (u : FrozenSlot I n q cap) : ℕ := grade u.1.1+u.1.2.val
def frozenPower {q cap : ℕ} (u : FrozenSlot I n q cap) (l : Fin n) : ℕ := (u.2 l).val

def frozenCoefficient (q «D» : ℕ) (rows : I → A₀ → X₀ → Pol₀) (z : X₀)
    (u : FrozenSlot I n q (n*«D»+q)) (a : A₀) : ℂ :=
  (frozenRow «D» u.1.2.val (rows u.1.1 a) z).coeff (boundedMomentExponent (n*«D»+q) u.2)

def frozenMark (q «D» : ℕ) (rows : I → A₀ → X₀ → Pol₀)
    (z : X₀) (d weight : ℝ) (ξ : StrongDual ℝ X₀) (Q R : X₀ →L[ℝ] X₀ →L[ℝ] ℝ) :
    PolynomialMark (FrozenSlot I n q (n*«D»+q)) n (criticalDim n) :=
  ⟨d,weight,ξ,Q,R,fun u => WithLp.toLp 2 (fun a => (frozenCoefficient q «D» rows z u a).re),
    fun u => WithLp.toLp 2 (fun a => (frozenCoefficient q «D» rows z u a).im)⟩

def frozenCoordinate (i : Fin n) : X₀ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i

/-- Both real coefficient slots of the frozen mark exactly give the same
Taylor polynomial. The external phase is restored after the pair has been
formed. -/
theorem frozenMark_polynomial (q «D» : ℕ) (rows : I → A₀ → X₀ → Pol₀) (grade : I → ℕ)
    (z Y : X₀) (d weight : ℝ) (ξ : StrongDual ℝ X₀) (Q R : X₀ →L[ℝ] X₀ →L[ℝ] ℝ) (a : A₀) :
    let T := frozenMark q «D» rows z d weight ξ Q R
    let real := T.polynomial frozenCoordinate (frozenGrade grade) frozenPower T.realCoeff Y
    let imag := T.polynomial frozenCoordinate (frozenGrade grade) frozenPower T.imagCoeff Y
    ((real a:ℝ):ℂ)+Complex.I*(imag a:ℂ)=∑ i,(d:ℂ)^grade i*frozenRead q «D» (rows i a) z Y d := by
  intro T real imag
  let cap := n*«D»+q
  let row (u : FrozenSlot I n q cap) : ℝ := d^(frozenGrade grade u)*∏ l,(Y l)^frozenPower u l
  let part (b : Bool) (u : FrozenSlot I n q cap) : Y₀ :=
    WithLp.toLp 2 (fun j : A₀ => channelRead b (frozenCoefficient q «D» rows z u j))
  have component (b : Bool) :
      (∑ u : FrozenSlot I n q cap,row u • part b u) a =
      ∑ u : FrozenSlot I n q cap,row u*channelRead b (frozenCoefficient q «D» rows z u a) := by
    let «π» : Y₀ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : A₀ => ℝ) a
    change «π» (∑ u : FrozenSlot I n q cap,row u • part b u) = _
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  change ((∑ u : FrozenSlot I n q cap,row u • part false u) a:ℂ)+
    Complex.I*((∑ u : FrozenSlot I n q cap,row u • part true u) a:ℂ)=_
  rw [component false,component true]
  push_cast
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  have reim (v : ℂ) : (v.re:ℂ)+Complex.I*(v.im:ℂ)=v := by apply Complex.ext <;> simp
  have combined (u) : (row u:ℂ)*((frozenCoefficient q «D» rows z u a).re:ℂ)+
      Complex.I*((row u:ℂ)*((frozenCoefficient q «D» rows z u a).im:ℂ)) =
      (row u:ℂ)*frozenCoefficient q «D» rows z u a := by
    calc
      _ = (row u:ℂ)*(((frozenCoefficient q «D» rows z u a).re:ℂ)+Complex.I*((frozenCoefficient q «D» rows z u a).im:ℂ)) := by ring
      _ = _ := congrArg (fun v => (row u:ℂ)*v) (reim _)
  refine Eq.trans (b := ∑ u : FrozenSlot I n q cap,(row u:ℂ)*frozenCoefficient q «D» rows z u a)
    (Finset.sum_congr rfl (fun u _ => combined u)) ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  unfold frozenRead
  rw [Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [eval_physical_box cap _ ((frozenRow_degree «D» k.val _ z).trans (by dsimp [cap]; omega)),Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [row,frozenGrade,frozenPower,frozenCoefficient]
  push_cast
  ring

/-- Smoothness of the frozen coefficients along the center, even though
the source reconstruction was defined only on an open chart. -/
theorem frozenRow_smooth {O : Set X₀} (op : IsOpen O) («D» l : ℕ) (rows : X₀ → Pol₀)
    (sr : SmoothCoefficientsOn O rows) : SmoothCoefficientsOn O (frozenRow «D» l rows) := by
  apply SmoothCoefficientsOn.sum Finset.univ
  intro b _
  apply (SmoothCoefficientsOn.const _).mul
  unfold entryTaylor
  apply (SmoothCoefficientsOn.const _).mul
  apply SmoothCoefficientsOn.sum Finset.univ
  intro word _
  apply (smoothPolyC _).mul (SmoothCoefficientsOn.const _)
  let f := fun x => (rows x).coeff (boundedMomentExponent «D» b)
  have jet : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ l f) O := by
    intro x hx
    exact (((sr _).contDiffAt (op.mem_nhds hx)).iteratedFDeriv_right (m:=∞) (by simp)).contDiffWithinAt
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l => X₀) ℂ (fun r => e₀ (word r))).contDiff.comp_contDiffOn jet

end Menu

section PurchasedReceiver

variable {S τ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [Fintype τ] {k : ℕ}
local notation "N₀" => E k
local notation:max "Terms" vs:arg => Fin (List.length vs) × Fin 3
local notation "coord" => (EuclideanSpace.equiv I₀ ℝ)

/-- The two coefficients on a fixed physical seed, with all positive
transport orders retained, are actual fields of a B growing menu. The
weight, frequency and Hessian are those belonging to this same Haar
mark. The early compact receiver window is shared by all Taylor orders
and both quadratures. -/
theorem exists_native_positive_primary_menu (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Matrix I₀ I₀ ℂ) (hsym : H.transpose=H) (hpos : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X₀) (vs : List Col₀) (q : ℕ) (weight : ℝ) (χ : X₀ → ℝ)
    (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (O : Set X₀) (op : IsOpen O) (o : X₀) (ho : o∈O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (hs : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ) :
    let «D» := n*(electedDegree vs+1)
    let rows := physicalReceiverRow basis j μ G frame strength H ξ vs
    let Q := markHessianForm H coord Complex.imCLM
    let R := markHessianForm H coord Complex.reCLM
    ∃ r>0,∃ T : GrowingPrimaryMenu (FrozenSlot (Terms vs) n q (n*«D»+q)) (ℝ × X₀) n,
      T.parameters=Icc (0:ℝ) 1 ×ˢ closedBall o r ∧ T.cutoff=χ ∧ T.coordinate=frozenCoordinate ∧
      T.grade=frozenGrade (ambientTermGrade vs) ∧ T.powers=frozenPower ∧
      (∀ z∈closedBall o r,∀ d,T.mark (d,z)=frozenMark q «D» rows z d weight ξ Q R) ∧
      ∃ C≥0,∃ c>0,∀ z∈closedBall o r,∀ Y : X₀,∀ d∈Ioc (0:ℝ) 1,
        (∀ t∈Icc (0:ℝ) 1,z+t • (d • Y)∈closedBall o r) →
        ∀ im a,
          let x := z+d • Y
          let M := T.mark (d,z)
          let U := M.polynomial T.coordinate T.grade T.powers M.realCoeff Y
          let V := M.polynomial T.coordinate T.grade T.powers M.imagCoeff Y
          |reconstructedPosition j μ G (covectorChannel im (pulledPrimary H hsym hpos ξ z d vs))
              frame strength x a-channelRead im ((d:ℂ)^2*primaryCarrier H ξ z d x*((U a:ℂ)+Complex.I*(V a:ℂ)))| ≤
            C*d^(q+3)*Real.exp (-c*‖Y‖^2) := by
  intro «D» rows Q R
  obtain ⟨r,rp,η,sη,supp,one⟩ := exists_ground_cut op ho
  let K := closedBall o r
  have inside : K⊆O := by
    intro z hz
    apply supp
    apply subset_tsupport
    change η z ≠ 0
    rw [(one z hz).eq_of_nhds]
    exact one_ne_zero
  have smoothRow (i : Terms vs) (a : A₀) : SmoothCoefficientsOn O (rows i a) :=
    physicalReceiverRow_smooth basis j μ α G frame strength H ξ vs O op phys imm hf hs normal i a
  let J := FrozenSlot (Terms vs) n q (n*«D»+q)
  let raw (t : ℝ × X₀) : PolynomialMark J n (criticalDim n) :=
    let M := frozenMark q «D» rows t.2 t.1 weight ξ Q R
    {M with realCoeff := fun u => η t.2 • M.realCoeff u, imagCoeff := fun u => η t.2 • M.imagCoeff u}
  have coeffReg (u : J) (im : Bool) :
      ContDiffOn ℝ ∞ (fun z : X₀ => (WithLp.toLp 2 (fun a : A₀ =>
        channelRead im (frozenCoefficient q «D» rows z u a)) : Y₀)) O := by
    apply (EuclideanSpace.equiv A₀ ℝ).symm.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro a
    exact (channelRead im).contDiff.comp_contDiffOn
      (frozenRow_smooth op «D» u.1.2.val (rows u.1.1 a) (smoothRow _ _) _)
  have both (u : J) (im : Bool) : ContDiff ℝ ∞ (fun t : ℝ × X₀ =>
      η t.2 • (WithLp.toLp 2 (fun a : A₀ =>
        channelRead im (frozenCoefficient q «D» rows t.2 u a)) : Y₀)) :=
    (ground_cut_extension O op _ (coeffReg u im) η sη supp).comp contDiff_snd
  have sr : PolynomialMarkSmooth raw := ⟨contDiff_fst,contDiff_const,contDiff_const,contDiff_const,contDiff_const,
    fun u => both u false,fun u => both u true⟩
  let K₀ := Icc (0:ℝ) 1 ×ˢ K
  have compact : IsCompact K := isCompact_closedBall _ _
  obtain ⟨lam₀,lamp,floor⟩ := exists_spatialGaussian_floor raw sr K₀ (isCompact_Icc.prod compact)
    (fun _ _ => markHessianForm_definite H coord hsym hpos)
  let T : GrowingPrimaryMenu J (ℝ × X₀) n :=
    ⟨raw,sr,χ,compactχ,smoothχ,frozenCoordinate,frozenGrade (ambientTermGrade vs),frozenPower,
      K₀,isCompact_Icc.prod compact,lam₀,lamp,floor⟩
  have mark (z : X₀) (hz : z∈K) (d : ℝ) : T.mark (d,z)=frozenMark q «D» rows z d weight ξ Q R := by
    simp only [T,raw,(one z hz).eq_of_nhds,one_smul] <;> rfl
  obtain ⟨F,fp,fee⟩ := exists_nativeReceiver_taylor_price basis j μ α G frame strength H ξ vs q
    O K op compact inside phys imm hf hs normal
  obtain ⟨_,_,c,hc,price⟩ := exists_primary_carrier_material_prices (Set.univ : Set Unit)
    isCompact_univ (fun _ => H) (fun _ => ξ) (fun _ _ => continuousOn_const) continuousOn_const
    (fun _ _ => hsym) (fun _ _ => hpos)
  have damp := (price () (mem_univ ())).2
  let L := n*«D»+q+1
  let B := (L.factorial:ℝ)*Real.exp (1+1/(2*c))
  refine ⟨r,rp,T,rfl,rfl,rfl,rfl,rfl,mark,F*B,by dsimp [B]; positivity,c/2,by positivity,?_⟩
  intro z hz Y d hd track im a x M U V
  have offset : primaryOffset z d x=Y := by
    simp only [x,primaryOffset,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hd.1.ne',one_smul]
  have expanded := physicalReceiverRow_position basis j μ G frame strength H hsym hpos ξ vs z x d hd.1 im a
  rw [offset] at expanded
  rw [expanded]
  have frozen : (U a:ℂ)+Complex.I*(V a:ℂ) =
      ∑ i : Terms vs,(d:ℂ)^ambientTermGrade vs i*frozenRead q «D» (rows i a) z Y d := by
    dsimp only [U,V,M]
    rw [mark z hz d]
    exact frozenMark_polynomial q «D» rows _ z Y d weight ξ Q R a
  rw [frozen,← map_sub,← mul_sub]
  have channel (v : ℂ) : |channelRead im v|≤‖v‖ := by
    cases im
    · exact Complex.abs_re_le_norm v
    · exact Complex.abs_im_le_norm v
  apply (channel _).trans
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd.1,primaryCarrier_norm,offset]
  have rawFee := fee a z Y d ⟨hd.1.le,hd.2⟩ track
  have expFee : Real.exp (-primaryDamping H Y)≤Real.exp (-c*‖Y‖^2) :=
    Real.exp_le_exp.mpr (by linarith [damp Y])
  have absorb := absorb_gaussian_power L hc ‖Y‖ (norm_nonneg Y)
  calc
    _ ≤ (d^2*Real.exp (-c*‖Y‖^2))*(F*d^(q+1)*(1+‖Y‖)^L) :=
      mul_le_mul (mul_le_mul_of_nonneg_left expFee (sq_nonneg _)) rawFee (norm_nonneg _) (by positivity)
    _ = (F*d^(q+3))*((1+‖Y‖)^L*Real.exp (-c*‖Y‖^2)) := by ring
    _ ≤ (F*d^(q+3))*(B*Real.exp (-(c/2)*‖Y‖^2)) :=
      mul_le_mul_of_nonneg_left absorb (mul_nonneg fp (pow_nonneg hd.1.le _))
    _ = _ := by ring

end PurchasedReceiver


section SameTransport

/-- The raw and normalized histories share the same image section. The
multiplier is on the actual polynomial row, so none of its four physical
ingredients can be normalized using a separately solved column. -/
theorem receiverPolynomial_scale (T : PrimaryStressArrays n A₀) (H : Matrix I₀ I₀ ℂ)
    (tan : X₀ → A₀ → I₀ → ℝ) (x : X₀) (a : A₀) (f : Col₀) (b : ℂ) (l : Fin 3) :
    receiverPolynomial T H tan x a (b • f) l=b • receiverPolynomial T H tan x a f l := by
  have envelope (i j : I₀) :
      envelopeRow 1 (whitenedHessian H) i ((b • f) j) =
        C b*envelopeRow 1 (whitenedHessian H) i (f j) := by
    simp only [Pi.smul_apply,smul_eq_C_mul,envelopeRow,pderiv_C_mul]
    ring
  have pull (A : I₀ → ℂ) (p : Col₀) :
      (∑ i,C (A i)*(C b*p i))=C b*∑ i,C (A i)*p i := by
    simp only [Finset.mul_sum,mul_left_comm]
  fin_cases l
  · change C Complex.I*(∑ i,C (T.carrier x a i)*((b • f) i))=b • (C Complex.I * ∑ i, C (T.carrier x a i) * f i)
    simp only [Pi.smul_apply,smul_eq_C_mul,pull]
    ring
  · change (∑ u,∑ v,C _*envelopeRow 1 _ u ((b • f) v)) = b • (∑ u,∑ v,C _*envelopeRow 1 _ u (f v))
    simp only [envelope,pull,smul_eq_C_mul,Finset.mul_sum,mul_left_comm]
  · change (∑ i,C _*((b • f) i))=b • (∑ i,C _*f i)
    simp only [Pi.smul_apply,smul_eq_C_mul,pull]

theorem rebasePolynomial_scale («D» : ℕ) (A : Matrix I₀ I₀ ℝ) (b : ℂ) (f : Pol₀) :
    rebasePolynomial «D» A (b • f)=b • rebasePolynomial «D» A f := by
  simp only [rebasePolynomial,smul_eq_C_mul,coeff_C_mul,map_mul,Finset.mul_sum,mul_assoc]

/-- For an arbitrary preselected section R, the actual normalized
coefficient at every positive or zero grade yields the same ambient row
scaled by b to exactly that grade. This identity is polynomial and
remains true at b=0. In estimates which undo it, b has to be positive. -/
theorem normalized_receiver_with_section {κ : Type*} [Fintype κ]
    (H : Matrix I₀ I₀ ℂ) (center : X₀) (car conn : X₀ → Matrix κ I₀ ℂ)
    (dir : I₀ → X₀ → Matrix κ I₀ ℂ) (R : Matrix I₀ κ ℂ) (L : Matrix (Fin 2) κ ℂ)
    (B : I₀ → ℂ) (U : Matrix I₀ (Fin 2) ℂ) (b : ℂ) (s : ℕ)
    (T : PrimaryStressArrays n A₀) (actualH : Matrix I₀ I₀ ℂ) (tan : X₀ → A₀ → I₀ → ℝ)
    (A : Matrix I₀ I₀ ℝ) («D» : ℕ) (x : X₀) (a : A₀) (l : Fin 3) :
    let P := stressOperators 1 H center car conn dir
    let vs := transportCoefficients P (Complex.I • car center) L B 1 U s R
    let ws := normalizedCoefficients (normalizedOperator b P) R L B 1 U b s
    ∀ i : Fin vs.length,∀ h : i.val<ws.length,
      rebasePolynomial «D» A (receiverPolynomial T actualH tan x a (ws.get ⟨i.val,h⟩) l)=
        b^(positiveGrade vs i) • rebasePolynomial «D» A (receiverPolynomial T actualH tan x a (vs.get i) l) := by
  intro P vs ws i h
  have same : ws=normalizeHistory b vs :=
    normalizedCoefficients_eq_raw P (fun k c f => stressOperators_scale 1 H center car conn dir k c f)
      R (Complex.I • car center) L B 1 U b s
  have read : ws.get ⟨i.val,h⟩=b^positiveGrade vs i • vs.get i := by
    trans (normalizeHistory b vs).get ⟨i.val,by simpa only [normalizeHistory_length] using i.isLt⟩
    · exact (by rintro _ _ rfl; rfl : ∀ (ws' : List Col₀) (h' : i.val < ws'.length), ws' = normalizeHistory b vs → ws'.get ⟨i.val, h'⟩ = (normalizeHistory b vs).get ⟨i.val, by simpa only [normalizeHistory_length] using i.isLt⟩) ws h same
    · exact normalizeHistory_get b vs i
  rw [read,receiverPolynomial_scale,rebasePolynomial_scale]

/-- Restoring the physical width after a normalized coefficient purchase.
The derivative/connection shift retains a true power of d, independently
of the transport grade restored with the ratio d/b. -/
theorem native_receiver_divided_width (T : PrimaryStressArrays n A₀) (H : Matrix I₀ I₀ ℂ)
    (tan : X₀ → A₀ → I₀ → ℝ) (x : X₀) (a : A₀) (f : Col₀) (d b : ℝ) (hb : 0<b)
    (k : ℕ) (s : Fin 3) (A : Matrix I₀ I₀ ℝ) («D» : ℕ) (Y : I₀ → ℂ) :
    (d:ℂ)^(k+s.val)*eval Y (rebasePolynomial «D» A (receiverPolynomial T H tan x a f s)) =
      ((d/b:ℝ):ℂ)^k*(d:ℂ)^s.val*eval Y
        (rebasePolynomial «D» A (receiverPolynomial T H tan x a ((b:ℂ)^k • f) s)) := by
  rw [receiverPolynomial_scale,rebasePolynomial_scale,smul_eq_C_mul,map_mul,eval_C,pow_add]
  push_cast
  have hbC : (b:ℂ)≠0 := by exact_mod_cast hb.ne'
  simp only [div_eq_mul_inv, mul_pow, inv_pow]
  field_simp [hbC] <;> ring

end SameTransport
end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
