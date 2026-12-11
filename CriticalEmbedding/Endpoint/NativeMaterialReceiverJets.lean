import CriticalEmbedding.Endpoint.NativePositivePrimaryMenu
import CriticalEmbedding.Endpoint.NativeKernelMaterial

/-!
# Material and receiver derivatives of the reconstructed native primary

A material parameter selects one normalized transport column with its own
positive Hessian, covector and physical Riesz lift. A second variable is
the receiving point. They coincide only where required by the physical
observation map. The width ratio and physical width have different roles
in the exact differentiated field.
-/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Matrix MvPolynomial Manifold Bundle
open Module (Basis)
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Matrix MatrixOrder ComplexOrder ComplexConjugate Classical
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Endpoint.GaussianPrimary
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1800000

variable {n : ℕ}
local notation "X₀" => E n
local notation "Y₀" => E (criticalDim n)
local notation "I₀" => Fin n
local notation "A₀" => Fin (criticalDim n)
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ
local notation "Pol₀" => MvPolynomial (Fin n) ℂ
local notation "Col₀" => Fin n → MvPolynomial (Fin n) ℂ
local notation "Mat₀" => Matrix I₀ I₀ ℂ

section MarkedRows

variable {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
local notation "N₀" => E k

private theorem materialC {«D» : Type*} [NormedAddCommGroup «D»] [NormedSpace ℝ «D»] {O : Set «D»}
    {f : «D» → ℂ} (h : ContDiffOn ℝ ∞ f O) :
    SmoothCoefficientsOn («ι»:=Fin n) O (fun z => C (f z)) := by
  simpa only [smul_eq_C_mul,mul_one] using
    SmoothCoefficientsOn.scale h (SmoothCoefficientsOn.const (1:Pol₀))

/-- Scalar polynomial extended along the first projection. This does not
freeze the angular/center derivatives of its coefficients. -/
theorem materialPoly_fst (O : Set Z) (U : Set X₀) (f : Z → Pol₀) (h : SmoothCoefficientsOn O f) :
    SmoothCoefficientsOn (O ×ˢ U) (fun t : Z × X₀ => f t.1) :=
  fun e => (h e).comp contDiffOn_fst (fun _ h => h.1)

theorem materialEnvelope_regular (Ω : Set Z) (H : Z → Mat₀) (f : Z → Pol₀)
    (sH : ∀ l i,ContDiffOn ℝ ∞ (fun p => H p l i) Ω) (sf : SmoothCoefficientsOn Ω f) (l : I₀) :
    SmoothCoefficientsOn Ω (fun p => envelopeRow 1 (H p) l (f p)) := by
  have lin : SmoothCoefficientsOn Ω (fun z => linearPhaseRow (H z l)) :=
    SmoothCoefficientsOn.sum Finset.univ _ fun i _ => (materialC (sH l i)).mul (SmoothCoefficientsOn.const _)
  exact ((SmoothCoefficientsOn.const _).mul (sf.partialDerivative l)).add
    (((SmoothCoefficientsOn.const _).mul lin).mul sf)

/-- Actual finite polynomial over the physical offset. All material
arguments of the elected column, Riesz lift, root and covector are kept.
A single early cap works for all columns of the normalized history. -/
def markedReceiverRow (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (f : Z → Col₀) («D» : ℕ)
    (a : A₀) (s : Fin 3) (p : Z × X₀) : Pol₀ :=
  rebasePolynomial («D»+1) (normalizedPhysicalMatrix (H p.1))
    (nativeReceiverPolynomial basis j μ G frame strength (H p.1) (ξ p.1) p.2 a (f p.1) s)

/-- Joint smoothness follows from the normalized physical column and the
original metric geometry. No smoothness hypothesis is placed on the
reconstructed polynomial or the resulting Hermitian tensor. -/
theorem markedReceiverRow_regular (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (f : Z → Col₀) («D» : ℕ)
    (Ω : Set Z) (O : Set X₀) (op : IsOpen O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (hH : ∀ i l,ContDiffOn ℝ ∞ (fun z => H z i l) Ω) (symm : ∀ z∈Ω,(H z).transpose=H z)
    (positive : ∀ z∈Ω,(phaseImaginaryWeight (H z)).PosDef)
    (hξ : ContDiffOn ℝ ∞ ξ Ω) (sf : SmoothColumnOn Ω f) (a : A₀) (s : Fin 3) :
    SmoothCoefficientsOn (Ω ×ˢ O) (markedReceiverRow basis j μ G frame strength H ξ f «D» a s) := by
  let rows := nativeAmbientRows basis j μ G frame strength
  have rowReg := nativeAmbientRows_smooth basis j μ α G frame strength O op phys imm hf ht normal
  have sg : ContDiffOn ℝ ∞ G O := fun x hx => (phys.regular x hx).contDiffWithinAt
  have static := physicalStressArrays_regular j G rows (0:StrongDual ℝ X₀) O op sg imm rowReg.1
  have root := (nativeRoot_material_entries H Ω hH symm positive).1
  have hess := whitenedHessian_material_entries H Ω hH symm positive
  have fst {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Z → V} (hg : ContDiffOn ℝ ∞ g Ω) :
      ContDiffOn ℝ ∞ (fun t : Z × X₀ => g t.1) (Ω ×ˢ O) :=
    hg.comp contDiffOn_fst (fun _ h => h.1)
  have snd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : X₀ → V} (hg : ContDiffOn ℝ ∞ g O) :
      ContDiffOn ℝ ∞ (fun t : Z × X₀ => g t.2) (Ω ×ˢ O) :=
    hg.comp contDiffOn_snd (fun _ h => h.2)
  have cp (i : I₀) := materialPoly_fst Ω O (fun z => f z i) (sf i)
  have car (i : I₀) : ContDiffOn ℝ ∞ (fun z : Z × X₀ => physicalKernelSymbol j rows (ξ z.1) z.2 a i) (Ω ×ˢ O) := by
    let cov := InnerProductSpace.toDual ℝ X₀ (e₀ i)
    let row := (contractionKernelCovectorOperator j.toLinearMap) cov
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((fst hξ).clm_apply (row.contDiff.comp_contDiffOn ((rowReg.1 a).comp contDiffOn_snd (fun _ h => h.2))))
  have derivative (l i : I₀) : ContDiffOn ℝ ∞ (fun z : Z × X₀ =>
      directionChange (nativeRoot (H z.1)) (fun v =>
        physicalKernelSymbol j rows (InnerProductSpace.toDual ℝ X₀ (e₀ v)) z.2) l a i) (Ω ×ˢ O) :=
    ContDiffOn.sum (s := Finset.univ) fun v _ => (Complex.ofRealCLM.contDiff.comp_contDiffOn (fst (root l v))).mul
      (snd (static.2.2 v a i))
  refine rebasePolynomial_smooth (Ω ×ˢ O) («D»+1) (fun p => normalizedPhysicalMatrix (H p.1))
    (fun p => nativeReceiverPolynomial basis j μ G frame strength (H p.1) (ξ p.1) p.2 a (f p.1) s)
    (fun l i => contDiffOn_const.mul (fst (root l i))) ?_
  fin_cases s
  · exact (SmoothCoefficientsOn.const _).mul (SmoothCoefficientsOn.sum Finset.univ _ fun i _ =>
      (materialC (car i)).mul (cp i))
  · exact SmoothCoefficientsOn.sum Finset.univ _ fun l _ =>
      SmoothCoefficientsOn.sum Finset.univ _ fun i _ =>
        (materialC (derivative l i)).mul (materialPoly_fst Ω O _
          (materialEnvelope_regular Ω (fun z => whitenedHessian (H z)) _ hess (sf i) l))
  · exact SmoothCoefficientsOn.sum Finset.univ _ fun i _ =>
      (materialC ((snd (static.2.1 a i)).add (Complex.ofRealCLM.contDiff.comp_contDiffOn (snd (rowReg.2 a i))))).mul (cp i)

/-- The scale and the moving mark are inserted at the same point in the
already chosen finite image-section recursion. -/
theorem markedReceiverRow_same_section {κ : Type*} [Fintype κ]
    (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ) (G : X₀ → Y₀)
    (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (center : Z → X₀)
    (car conn : Z → X₀ → Matrix κ I₀ ℂ) (dir : Z → I₀ → X₀ → Matrix κ I₀ ℂ)
    (R : Z → Matrix I₀ κ ℂ) (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → I₀ → ℂ)
    (U : Z → Matrix I₀ (Fin 2) ℂ) (b : Z → ℂ) (order «D» : ℕ) (p : Z) :
    let wh := fun v => whitenedHessian (H v)
    let Q := fun v => nativeMaterialOperator 1 (wh v) (center v) (car v) (conn v) (dir v) (b v)
    let P := stressOperators 1 (wh p) (center p) (car p) (conn p) (dir p)
    let vs := transportCoefficients P (Complex.I • car p (center p)) (L p) (B p) 1 (U p) order (R p)
    let fs := materialCoefficients Q R L B 1 U b order
    ∀ u : Fin fs.length,∀ h : u.val<vs.length,∀ a s x,
      markedReceiverRow basis j μ G frame strength H ξ (fs.get u) «D» a s (p,x) =
      b p^(positiveGrade vs ⟨u.val,h⟩) • rebasePolynomial («D»+1) (normalizedPhysicalMatrix (H p))
        (nativeReceiverPolynomial basis j μ G frame strength (H p) (ξ p) x a (vs.get ⟨u.val,h⟩) s) := by
  intro wh Q P vs fs u h a s x
  have listed := materialCoefficients_same_physical_wave 1 wh center car conn dir R L B U b order p
  have equal : (fs.get u) p = b p^(positiveGrade vs ⟨u.val,h⟩) • vs.get ⟨u.val,h⟩ := by
    have idx : u.val<(fs.map (fun g => g p)).length := by simpa only [List.length_map] using u.isLt
    have raw : u.val<(normalizeHistory (b p) vs).length := by simpa only [normalizeHistory_length] using h
    have get : (fs.map (fun g => g p)).get ⟨u.val,idx⟩=(normalizeHistory (b p) vs).get ⟨u.val,raw⟩ := by
      have eq : fs.map (fun g => g p)=normalizeHistory (b p) vs := listed
      have he := congrArg (fun l : List Col₀ => l[u.val]?) eq
      rw [List.getElem?_eq_getElem idx,List.getElem?_eq_getElem raw] at he
      exact Option.some.inj he
    exact (by simpa [List.get_eq_getElem] using get : (fs.get u) p=(normalizeHistory (b p) vs).get ⟨u.val,raw⟩).trans
      (normalizeHistory_get (b p) vs ⟨u.val,h⟩)
  unfold markedReceiverRow nativeReceiverPolynomial
  rw [equal,receiverPolynomial_scale,rebasePolynomial_scale]

end MarkedRows

section Velocity

/-- The two independent slots of the slow amplitude are the receiving
point and the chart offset. Their derivatives have physical multipliers
d² and d respectively. -/
def receiverVelocity (H : Mat₀) (ξ : StrongDual ℝ X₀) (d : ℝ)
    (F : X₀ × X₀ → ℂ) (x Y : X₀) (i : I₀) : ℂ :=
  Complex.I*((ξ (e₀ i):ℂ)+(d:ℂ)*eval (fun l => (Y l:ℂ)) (linearPhaseRow (H i)))*F (x,Y)+
    (d:ℂ)^2*fderiv ℝ F (x,Y) (e₀ i,0)+(d:ℂ)*fderiv ℝ F (x,Y) (0,e₀ i)

def receiverCochannel (H : Mat₀) (ξ : StrongDual ℝ X₀) (z : X₀) (d : ℝ)
    (F : X₀ × X₀ → ℂ) (x : X₀) : ℂ :=
  (d:ℂ)^2*primaryCarrier H ξ z d x*F (x,primaryOffset z d x)

theorem receiverCochannel_derivative (H : Mat₀) (ξ : StrongDual ℝ X₀) (z x : X₀)
    (d : ℝ) (hd : 0<d) (symm : H.transpose=H) (F : X₀ × X₀ → ℂ)
    (df : DifferentiableAt ℝ F (x,primaryOffset z d x)) (i : I₀) :
    fderiv ℝ (receiverCochannel H ξ z d F) x (e₀ i) =
      primaryCarrier H ξ z d x*receiverVelocity H ξ d F x (primaryOffset z d x) i := by
  let Y := primaryOffset z d x
  let J := (ContinuousLinearMap.id ℝ X₀).prod (d⁻¹ • ContinuousLinearMap.id ℝ X₀)
  have offset : HasFDerivAt (primaryOffset z d) (d⁻¹ • ContinuousLinearMap.id ℝ X₀) x := by
    exact ((hasFDerivAt_id x).sub_const z).const_smul d⁻¹
  have graph : HasFDerivAt (fun y => (y,primaryOffset z d y)) J x := (hasFDerivAt_id x).prodMk offset
  have amp := df.hasFDerivAt.comp x graph
  have c := (primaryCarrier_smooth H ξ z d).differentiable (by simp) x
  have deriv := ((c.hasFDerivAt.const_mul ((d:ℂ)^2)).mul amp).fderiv
  have split : J (e₀ i) = ((e₀ i,0):X₀ × X₀)+d⁻¹ • (0,e₀ i) := by
    ext <;> simp [J]
  unfold receiverCochannel receiverVelocity
  rw [show fderiv ℝ (fun y => (d:ℂ)^2*primaryCarrier H ξ z d y*F (y,primaryOffset z d y)) x =
    _ from deriv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,Complex.real_smul,smul_eq_mul,Function.comp_apply]
  rw [split,map_add,map_smul,primaryCarrier_fderiv_basis H ξ z d symm x i]
  simp only [Complex.real_smul,Complex.ofReal_inv]
  field_simp [show (d:ℂ)≠0 from by exact_mod_cast hd.ne'] <;> ring

/-- Algebraic cancellation for the true non-unit carrier. Both
quadratures carry the same spatial center and the same native phase. -/
theorem receiver_channel_product (p u v : ℂ) :
    (p*u).re*(p*v).re+(p*u).im*(p*v).im=‖p‖^2*(u.re*v.re+u.im*v.im) := by
  rw [Complex.sq_norm]
  simp only [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

def receiverEnergyRows (H : Mat₀) (ξ : StrongDual ℝ X₀) (d : ℝ) (F : A₀ → X₀ × X₀ → ℂ)
    (x Y : X₀) (i l : I₀) : ℝ :=
  (1/2:ℝ)*∑ a,let v := receiverVelocity H ξ d (F a) x Y i
               let w := receiverVelocity H ξ d (F a) x Y l
               v.re*w.re+v.im*w.im

/-- Actual Hermitian Gram on the native coordinate vectors, including
material/Riesz reconstruction derivatives. The rapidly oscillating
carrier cancels; its exact positive quadratic damping remains. -/
theorem receiver_hermitian (H : Mat₀) (ξ : StrongDual ℝ X₀) (z x : X₀) (d : ℝ)
    (hd : 0<d) (symm : H.transpose=H) (F : A₀ → X₀ × X₀ → ℂ)
    (hF : ∀ a,DifferentiableAt ℝ (F a) (x,primaryOffset z d x)) (i l : I₀) :
    let f := fun a => receiverCochannel H ξ z d (F a)
    let v := fun a t => fderiv ℝ (f a) x (e₀ t)
    (1/2:ℝ)*∑ a,((v a i).re*(v a l).re+(v a i).im*(v a l).im) =
      receiverEnergyRows H ξ d F x (primaryOffset z d x) i l*
        Real.exp (-(2*primaryDamping H (primaryOffset z d x))) := by
  intro f v
  have eq (a t) : v a t = primaryCarrier H ξ z d x*receiverVelocity H ξ d (F a) x (primaryOffset z d x) t :=
    receiverCochannel_derivative H ξ z x d hd symm _ (hF a) t
  have back (r : ℝ) : Real.exp (-r)^2=Real.exp (-(2*r)) := by rw [sq,← Real.exp_add]; congr 1; ring
  unfold receiverEnergyRows
  rw [mul_assoc (1/2:ℝ) _ (Real.exp _),Finset.sum_mul]
  apply congrArg (fun t : ℝ => (1/2:ℝ)*t)
  apply Finset.sum_congr rfl
  intro a _
  rw [eq a i,eq a l,receiver_channel_product,primaryCarrier_norm,back]
  exact mul_comm _ _

/-- The true ambient reconstruction is recovered in both coordinates from
the dyadic-frequency carrier and the same finite width-ratio wave. This
function may subsequently be differentiated in x on its physical domain. -/
def receiverAmplitude {I : Type*} [Fintype I] (grade shift : I → ℕ) (d t : ℝ)
    (P : I → A₀ → X₀ → Pol₀) (a : A₀) (v : X₀ × X₀) : ℂ :=
  ∑ i,(t:ℂ)^grade i*(d:ℂ)^shift i*eval (fun j => (v.2 j:ℂ)) (P i a v.1)

theorem receiverAmplitude_physical {S τ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ} (basis : Basis τ ℝ S)
    (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ) (G : X₀ → Y₀)
    (frame : X₀ → E k →L[ℝ] Y₀) (strength : X₀ → E k →L[ℝ] E k)
    (H : Mat₀) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X₀) (z : X₀) (d b : ℝ) (hd : 0<d) (hb : 0<b) (vs : List Col₀) :
    let T := physicalStressArrays j G (nativeAmbientRows basis j μ G frame strength) ξ
    let P := fun (u : Fin vs.length × Fin 3) a x =>
      rebasePolynomial (electedDegree vs+1) (normalizedPhysicalMatrix H)
        (receiverPolynomial T H (tangentialReceiver μ G) x a ((b:ℂ)^(positiveGrade vs u.1) • vs.get u.1) u.2)
    let F := receiverAmplitude (fun u : Fin vs.length × Fin 3 => positiveGrade vs u.1) (fun u => u.2.val) d (d/b) P
    ∀ im a x,reconstructedPosition j μ G (covectorChannel im (pulledPrimary H hs hp ξ z d vs)) frame strength x a =
      channelRead im (receiverCochannel H ξ z d (F a) x) := by
  intro T P F im a x
  rw [physicalReceiverRow_position basis j μ G frame strength H hs hp ξ vs z x d hd im a]
  apply congrArg (channelRead im)
  apply congrArg (fun v => (d:ℂ)^2*primaryCarrier H ξ z d x*v)
  exact Finset.sum_congr rfl fun u _ => native_receiver_divided_width T H _ x a _ d b hb _ u.2 _ _ _

end Velocity

section Dephased

variable {P J : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype J]
local notation "D₀" => P × X₀

/-- Receiver evaluation is polynomial in the unbounded offset, while
the real inverse, shape, selected column and its positive grade are
material parameters. -/
def mixedAmplitude (grade shift : J → ℕ) (width ratio : P → ℝ)
    (P₀ : J → A₀ → P → Pol₀) (a : A₀) (q : D₀) : ℂ :=
  ∑ i,(ratio q.1:ℂ)^grade i*(width q.1:ℂ)^shift i*
    eval (fun l => (q.2 l:ℂ)) (P₀ i a q.1)

def mixedSlowVelocity (lift : X₀ →L[ℝ] P) (H : P → Mat₀) (ξ : P → StrongDual ℝ X₀)
    (width : P → ℝ) (F : D₀ → ℂ) (q : D₀) (i : I₀) : ℂ :=
  Complex.I*((ξ q.1 (e₀ i):ℂ)+(width q.1:ℂ)*eval (fun l => (q.2 l:ℂ)) (linearPhaseRow (H q.1 i)))*F q+
    (width q.1:ℂ)^2*fderiv ℝ F q (lift (e₀ i),0)+(width q.1:ℂ)*fderiv ℝ F q (0,e₀ i)

def mixedSlowEnergy (lift : X₀ →L[ℝ] P) (H : P → Mat₀) (ξ : P → StrongDual ℝ X₀)
    (width weight : P → ℝ) (F : A₀ → D₀ → ℂ) (i l : I₀) (q : D₀) : ℝ :=
  weight q.1*((1/2:ℝ)*∑ a,let v := mixedSlowVelocity lift H ξ width (F a) q i
                            let w := mixedSlowVelocity lift H ξ width (F a) q l
                            v.re*w.re+v.im*w.im) * Real.exp (-(2*primaryDamping (H q.1) q.2))

/-- The lift can be the physical receiver summand of a larger material
product. Exact agreement is needed only as a germ of the physical
translation; all the other material coordinates remain fixed there. -/
theorem mixedSlowVelocity_read (lift : X₀ →L[ℝ] P) (H : P → Mat₀) (ξ : P → StrongDual ℝ X₀)
    (width : P → ℝ) (F : D₀ → ℂ) (p : P) (x Y : X₀) (i : I₀)
    (hf : DifferentiableAt ℝ F (p,Y)) :
    mixedSlowVelocity lift H ξ width F (p,Y) i =
      receiverVelocity (H p) (ξ p) (width p) (fun t => F (p+lift (t.1-x),t.2)) x Y i := by
  let J : X₀ × X₀ →L[ℝ] D₀ := (lift.comp (ContinuousLinearMap.fst ℝ X₀ X₀)).prod
    (ContinuousLinearMap.snd ℝ X₀ X₀)
  let chart := fun t : X₀ × X₀ => (p+lift (t.1-x),t.2)
  have chartD : HasFDerivAt chart J (x,Y) :=
    ((((lift.hasFDerivAt).comp (x,Y) ((ContinuousLinearMap.fst ℝ X₀ X₀).hasFDerivAt.sub_const x)).const_add p).prodMk
      (ContinuousLinearMap.snd ℝ X₀ X₀).hasFDerivAt)
  have base : chart (x,Y)=(p,Y) := by simp [chart]
  have deriv : fderiv ℝ (F ∘ chart) (x,Y)=(fderiv ℝ F (p,Y)).comp J := by
    have reg : DifferentiableAt ℝ F (chart (x,Y)) := by rwa [base]
    rw [fderiv_comp _ reg chartD.differentiableAt,base,chartD.fderiv]
  change _=Complex.I*_ * _+_*fderiv ℝ (F ∘ chart) (x,Y) _+_*fderiv ℝ (F ∘ chart) (x,Y) _
  rw [deriv]
  simp [mixedSlowVelocity,J,chart]

private theorem slowDerivativeGrowth {«D» V : Type*} [NormedAddCommGroup «D»] [NormedSpace ℝ «D»]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : «D» → V} (h : Function.HasTemperateGrowth f) :
    Function.HasTemperateGrowth (fderiv ℝ f) := by
  refine ⟨h.1.fderiv_right (by simp),?_⟩
  intro j
  obtain ⟨k,C,b⟩ := h.2 (j+1)
  exact ⟨k,C,fun x => (norm_iteratedFDeriv_fderiv (𝕜:=ℝ)).trans_le (b x)⟩

private theorem slowApplyGrowth {«D» A V : Type*} [NormedAddCommGroup «D»] [NormedSpace ℝ «D»]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : «D» → A →L[ℝ] V} {g : «D» → A} (h : Function.HasTemperateGrowth f) (k : Function.HasTemperateGrowth g) :
    Function.HasTemperateGrowth (fun t => f t (g t)) :=
  (ContinuousLinearMap.apply ℝ V).flip.bilinear_hasTemperateGrowth h k

private theorem slowProdGrowth {«D» : Type*} [NormedAddCommGroup «D»] [NormedSpace ℝ «D»]
    {κ : Type*} (s : Finset κ) (f : κ → «D» → ℂ) (growth : ∀ v∈s,Function.HasTemperateGrowth (f v)) :
    Function.HasTemperateGrowth (fun q => ∏ v∈s,f v q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Function.HasTemperateGrowth.const (E:=«D») (1:ℂ))
  | insert i s off ih =>
    simp only [Finset.prod_insert off]
    exact (growth i (Finset.mem_insert_self ..)).mul (ih (fun v hv => growth v (Finset.mem_insert_of_mem hv)))

/-- The coefficient-box model can be freely cut off outside the chosen
material guard. No cutoff is put on Y, even for a growing window. -/
def receiverBoxExtension («D» : ℕ) (row : P → Pol₀) (η : P → ℝ) (q : D₀) : ℂ :=
  ∑ b : I₀ → Fin («D»+1),((η q.1:ℂ)*(row q.1).coeff (boundedMomentExponent «D» b))*
    ∏ i,(q.2 i:ℂ)^(b i).val

theorem receiverBoxExtension_growth [FiniteDimensional ℝ P] («D» : ℕ) (row : P → Pol₀)
    (O : Set P) (op : IsOpen O) (reg : SmoothCoefficientsOn O row) (η : P → ℝ)
    (sη : ContDiff ℝ ∞ η) (cη : HasCompactSupport η) (support : tsupport η⊆O) :
    Function.HasTemperateGrowth (receiverBoxExtension «D» row η) := by
  have hp := (ContinuousLinearMap.fst ℝ P X₀).hasTemperateGrowth
  have y (i : I₀) := (Complex.ofRealCLM.comp ((PiLp.proj 2 (fun _ : I₀ => ℝ) i).comp
    (ContinuousLinearMap.snd ℝ P X₀))).hasTemperateGrowth
  apply Function.HasTemperateGrowth.sum
  intro b _
  have compact := cη.smul_right (f':=fun z => (row z).coeff (boundedMomentExponent «D» b))
  have coeff := compact.hasTemperateGrowth (ground_cut_extension O op _ (reg _) η sη support)
  exact (coeff.comp hp).mul (slowProdGrowth Finset.univ _ (fun i _ => (y i).pow (b i).val))

theorem receiverBoxExtension_germ («D» : ℕ) (row : P → Pol₀) (O : Set P) (op : IsOpen O)
    (degree : ∀ z∈O,(row z).totalDegree≤«D») (η : P → ℝ) {p : P} (inside : p∈O)
    (one : η =ᶠ[𝓝 p] fun _ => 1) (Y : X₀) :
    receiverBoxExtension «D» row η =ᶠ[𝓝 (p,Y)] fun q => eval (fun i => (q.2 i:ℂ)) (row q.1) := by
  filter_upwards [continuous_fst.continuousAt.eventually one,
    continuous_fst.continuousAt.eventually (op.mem_nhds inside)] with q h hs
  simp only [receiverBoxExtension,h,Complex.ofReal_one,one_mul,eval_physical_box «D» _ (degree _ hs)]

/-- Build a tempered representative over the whole offset space,
agreeing near the purchased compact material body. The actual positive
quadratic form is untouched on that body. -/
theorem exists_receiver_energy_model [FiniteDimensional ℝ P] («D» : ℕ)
    (O K : Set P) (op : IsOpen O) (inside : K⊆O)
    (η : P → ℝ) (sη : ContDiff ℝ ∞ η) (cη : HasCompactSupport η) (supp : tsupport η⊆O)
    (one : ∀ p∈K,η =ᶠ[𝓝 p] fun _ => 1) (grade shift : J → ℕ)
    (width ratio weight : P → ℝ) (H : P → Mat₀) (ξ : P → StrongDual ℝ X₀)
    (P₀ : J → A₀ → P → Pol₀) (lift : X₀ →L[ℝ] P) (i l : I₀)
    (sw : ContDiffOn ℝ ∞ width O) (sr : ContDiffOn ℝ ∞ ratio O) (swt : ContDiffOn ℝ ∞ weight O)
    (sH : ∀ a b,ContDiffOn ℝ ∞ (fun p => H p a b) O) (sξ : ContDiffOn ℝ ∞ ξ O)
    (sp : ∀ j a,SmoothCoefficientsOn O (P₀ j a)) (degree : ∀ j a,∀ p∈O,(P₀ j a p).totalDegree≤«D») :
    let F := mixedAmplitude grade shift width ratio P₀
    let E := mixedSlowEnergy lift H ξ width weight F i l
    ∃ A Q : D₀ → ℝ,Function.HasTemperateGrowth A ∧ Function.HasTemperateGrowth Q ∧
      (∀ p∈K,∀ Y,Q (p,Y)=2*primaryDamping (H p) Y) ∧
      ∀ p∈K,∀ Y,E =ᶠ[𝓝 (p,Y)] fun t => A t*Real.exp (-Q t) := by
  intro F E
  let pr := ContinuousLinearMap.fst ℝ P X₀
  let py := ContinuousLinearMap.snd ℝ P X₀
  let localized {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : P → V) := fun q : D₀ => η q.1 • f q.1
  have growth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : P → V) (sf : ContDiffOn ℝ ∞ f O) :
      Function.HasTemperateGrowth (localized f) :=
    (cη.smul_right.hasTemperateGrowth (ground_cut_extension O op f sf η sη supp)).comp pr.hasTemperateGrowth
  have germ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : P → V) {p : P} (hp : p∈K) (Y : X₀) :
      localized f =ᶠ[𝓝 (p,Y)] fun q => f q.1 := by
    filter_upwards [continuous_fst.continuousAt.eventually (one p hp)] with q h
    simp only [localized,h,one_smul]
  let Yc (i : I₀) := Complex.ofRealCLM.comp ((PiLp.proj 2 (fun _ : I₀ => ℝ) i).comp py)
  let h (a b : I₀) := localized (fun p => H p a b)
  let u := localized ξ
  let d : D₀ → ℂ := fun t => Complex.ofReal (localized (V := ℝ) width t)
  let r : D₀ → ℂ := fun t => Complex.ofReal (localized (V := ℝ) ratio t)
  have hd := Complex.ofRealCLM.hasTemperateGrowth.comp (growth width sw)
  have hr := Complex.ofRealCLM.hasTemperateGrowth.comp (growth ratio sr)
  let f (a : A₀) := fun t => ∑ j,r t^grade j*d t^shift j*receiverBoxExtension «D» (P₀ j a) η t
  have sf (a) : Function.HasTemperateGrowth (f a) := Function.HasTemperateGrowth.sum fun j _ =>
    (((hr.pow (grade j)).mul (hd.pow (shift j))).mul
      (receiverBoxExtension_growth «D» (P₀ j a) O op (sp j a) η sη cη supp))
  let vel (a : A₀) (i : I₀) (t : D₀) :=
    Complex.I*((u t (e₀ i):ℂ)+d t*∑ v,h i v t*Yc v t)*f a t+
      d t^2*fderiv ℝ (f a) t (lift (e₀ i),0)+d t*fderiv ℝ (f a) t (0,e₀ i)
  have hv (a i) : Function.HasTemperateGrowth (vel a i) := by
    have face := Complex.ofRealCLM.hasTemperateGrowth.comp (slowApplyGrowth (growth ξ sξ)
      (Function.HasTemperateGrowth.const (E:=D₀) (e₀ i)))
    have phase := Function.HasTemperateGrowth.sum (s:=Finset.univ) (fun v _ =>
      (growth _ (sH i v)).mul (Yc v).hasTemperateGrowth)
    have dv (v : D₀) := slowApplyGrowth (slowDerivativeGrowth (sf a)) (Function.HasTemperateGrowth.const (E:=D₀) v)
    exact (((((Function.HasTemperateGrowth.const Complex.I).mul (face.add (hd.mul phase))).mul (sf a)).add
      ((hd.pow 2).mul (dv _))).add (hd.mul (dv _)))
  let A := fun q : D₀ => localized weight q*((1/2:ℝ)*∑ a,
    (vel a i q).re*(vel a l q).re+(vel a i q).im*(vel a l q).im)
  have ag : Function.HasTemperateGrowth A := (growth weight swt).mul ((Function.HasTemperateGrowth.const _).mul
    (Function.HasTemperateGrowth.sum (fun a _ =>
      ((Complex.reCLM.hasTemperateGrowth.comp (hv a i)).mul (Complex.reCLM.hasTemperateGrowth.comp (hv a l))).add
      ((Complex.imCLM.hasTemperateGrowth.comp (hv a i)).mul (Complex.imCLM.hasTemperateGrowth.comp (hv a l))))))
  let Q := fun q : D₀ => (∑ a,∑ b,h a b q*Yc a q*Yc b q).im
  have qg : Function.HasTemperateGrowth Q := Complex.imCLM.hasTemperateGrowth.comp (Function.HasTemperateGrowth.sum
    fun a _ => Function.HasTemperateGrowth.sum fun b _ =>
      ((growth _ (sH a b)).mul (Yc a).hasTemperateGrowth).mul (Yc b).hasTemperateGrowth)
  have quad {p : P} (hp : p∈K) (Y : X₀) : Q =ᶠ[𝓝 (p,Y)] fun q => 2*primaryDamping (H q.1) q.2 := by
    filter_upwards [continuous_fst.continuousAt.eventually (one p hp)] with t h1
    simp only [Q,h,localized,h1,one_smul,primaryDamping,primaryHessian_apply]
    dsimp only [Yc,py,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply]
    ring
  refine ⟨A,Q,ag,qg,fun p hp Y => (quad hp Y).self_of_nhds,?_⟩
  intro p hp Y
  have eqF (a : A₀) : f a =ᶠ[𝓝 (p,Y)] F a := by
    have all : ∀ᶠ q in 𝓝 (p,Y),∀ j,receiverBoxExtension «D» (P₀ j a) η q =
        eval (fun l => (q.2 l:ℂ)) (P₀ j a q.1) :=
      Filter.eventually_all.mpr (fun j => receiverBoxExtension_germ «D» (P₀ j a) O op (degree j a) η (inside hp) (one p hp) Y)
    filter_upwards [all,germ ratio hp Y,germ width hp Y] with q h a' b'
    simp only [f,F,mixedAmplitude,r,d,h,a',b']
  have eqV (a l) : vel a l =ᶠ[𝓝 (p,Y)] fun t => mixedSlowVelocity lift H ξ width (F a) t l := by
    filter_upwards [eqF a,(eqF a).fderiv,germ width hp Y,germ ξ hp Y,
      Filter.eventually_all.mpr (fun v => germ (fun p => H p l v) hp Y)] with t e de dw face mat
    simp only [vel,mixedSlowVelocity,linearPhaseRow,map_sum,map_mul,eval_X,eval_C,u,h,d,
      e,de,dw,face,mat,Yc,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,py]
  filter_upwards [quad hp Y,germ weight hp Y,Filter.eventually_all.mpr (fun a => eqV a i),
    Filter.eventually_all.mpr (fun a => eqV a l)] with t q w vi vl
  simp only [E,mixedSlowEnergy,A,q,w,vi,vl]

end Dephased

section CompactPrice

variable {P J : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype J]
local notation "D₀" => P × X₀

/-- A single fee on any compact material set inside the open physical
guard. The finite cover is constructed before the width, selected site
or offset is chosen. The unbounded Y variable is present in all mixed jets. -/
theorem exists_compact_receiver_energy_jets (N «D» : ℕ) (O K : Set P) (op : IsOpen O)
    (compact : IsCompact K) (inside : K⊆O) (grade shift : J → ℕ)
    (width ratio weight : P → ℝ) (H : P → Mat₀) (ξ : P → StrongDual ℝ X₀)
    (P₀ : J → A₀ → P → Pol₀) (lift : X₀ →L[ℝ] P) (i l : I₀)
    (sw : ContDiffOn ℝ ∞ width O) (sr : ContDiffOn ℝ ∞ ratio O) (swt : ContDiffOn ℝ ∞ weight O)
    (sH : ∀ a b,ContDiffOn ℝ ∞ (fun p => H p a b) O) (sξ : ContDiffOn ℝ ∞ ξ O)
    (symm : ∀ p∈K,(H p).transpose=H p) (positive : ∀ p∈K,(phaseImaginaryWeight (H p)).PosDef)
    (sp : ∀ j a,SmoothCoefficientsOn O (P₀ j a)) (degree : ∀ j a,∀ p∈O,(P₀ j a p).totalDegree≤«D») :
    let F := mixedAmplitude grade shift width ratio P₀
    let E := mixedSlowEnergy lift H ξ width weight F i l
    ∃ c>0,∃ C>0,∀ p∈K,∀ Y : X₀,ContDiffAt ℝ ∞ E (p,Y) ∧
      ∀ j≤N,‖iteratedFDeriv ℝ j E (p,Y)‖≤C*Real.exp (-c*‖Y‖^2) := by
  intro F E
  obtain ⟨_,_,c,cp,damp⟩ := exists_primary_carrier_material_prices K compact H ξ
    (fun a b => (sH a b).continuousOn.mono inside) (sξ.continuousOn.mono inside) symm positive
  have patch (p : K) : ∃ r>0,∃ C>0,∀ z∈K∩closedBall (p:P) r,∀ Y : X₀,
      ContDiffAt ℝ ∞ E (z,Y) ∧ ∀ j≤N,‖iteratedFDeriv ℝ j E (z,Y)‖≤C*Real.exp (-c*‖Y‖^2) := by
    let U := O∩ball (p:P) 1
    obtain ⟨r,rp,η,sη,supp,one⟩ := exists_ground_cut (op.inter isOpen_ball)
      (show (p:P)∈U from ⟨inside p.property,mem_ball_self one_pos⟩)
    have compactη : HasCompactSupport η :=
      (isCompact_closedBall (p:P) 1).of_isClosed_subset (isClosed_tsupport η)
        (fun _ h => ball_subset_closedBall ((supp h).2))
    let L := K∩closedBall (p:P) r
    have close : IsCompact L := compact.inter_right isClosed_closedBall
    obtain ⟨A,Q,ag,qg,eq,«near»⟩ := exists_receiver_energy_model «D» O L op
      (fun _ h => inside h.1) η sη compactη (fun _ h => (supp h).1)
      (fun _ h => one _ h.2) grade shift width ratio weight H ξ P₀ lift i l sw sr swt sH sξ sp degree
    have floor (z) (hz : z∈L) (Y : X₀) : (2*c)*‖Y‖^2 ≤ Q (z,Y) := by
      rw [eq z hz Y]
      linarith [(damp z hz.1).2 Y]
    obtain ⟨C,hC,all⟩ := gaussian_mixed_moment A Q ag qg L close (by positivity : 0<2*c) floor N 0
    have regular : ContDiff ℝ ∞ (fun z => A z*Real.exp (-Q z)) := ag.1.mul (Real.contDiff_exp.comp qg.1.neg)
    refine ⟨r,rp,C,hC,?_⟩
    intro z hz Y
    have germ := «near» z hz Y
    refine ⟨regular.contDiffAt.congr_of_eventuallyEq germ,?_⟩
    intro j hj
    rw [(germ.iteratedFDeriv ℝ j).self_of_nhds]
    simpa only [pow_zero,one_mul,show 2*c/2=c by ring] using all z hz Y j hj
  choose r hr cap hcap paid using patch
  let V := fun p : K => ball (p:P) (r p)
  have cover : K⊆⋃ p : K,V p := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr _)⟩
  obtain ⟨s,finiteCover⟩ := compact.elim_finite_subcover V (fun _ => isOpen_ball) cover
  have sumNonneg : 0≤∑ p∈s,cap p := Finset.sum_nonneg (fun p _ => (hcap p).le)
  refine ⟨c,cp,1+∑ p∈s,cap p,by linarith,?_⟩
  intro z hz Y
  obtain ⟨p,hit⟩ := mem_iUnion.mp (finiteCover hz)
  obtain ⟨hs,hit⟩ := mem_iUnion.mp hit
  have localBound := paid p z ⟨hz,ball_subset_closedBall hit⟩ Y
  refine ⟨localBound.1,?_⟩
  intro j hj
  have capLe := Finset.single_le_sum (s:=s) (f:=cap) (fun v _ => (hcap v).le) hs
  apply (localBound.2 j hj).trans
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Taylor expansion of every mixed material/observation jet along the
actual receiver track. The origin, endpoint and segment always have the
same Y. The velocity of the track is allowed to grow linearly in Y.
The Gaussian moment is bought before the width-ratio h is selected. -/
theorem compact_receiver_taylor_from_jets (m q : ℕ) (E : D₀ → ℝ) (K : Set P)
    (c C : ℝ) (hc : 0<c) (hC : 0≤C)
    (paid : ∀ p∈K,∀ Y : X₀,ContDiffAt ℝ ∞ E (p,Y) ∧ ∀ j≤q+1+m,
      ‖iteratedFDeriv ℝ j E (p,Y)‖≤C*Real.exp (-c*‖Y‖^2)) :
    ∃ A≥0,∀ p v : P,∀ Y : X₀,‖v‖≤1+‖Y‖ → ∀ h : ℝ,0≤h →
      (∀ t∈Icc (0:ℝ) 1,p+t • (h • v)∈K) → ∀ j≤m,
        let row := iteratedFDeriv ℝ j E
        ‖row (p+h • v,Y)-frechetTaylor row q (p,Y) (h • (v,0))‖ ≤
          A*h^(q+1)*Real.exp (-(c/2)*‖Y‖^2) := by
  let A := C/(q.factorial:ℝ)*((q+1).factorial*Real.exp (1+1/(2*c)))
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro p v Y hv h hh track j hj row
  have path (t : ℝ) : ((p,Y):D₀)+t • (h • (v,0))=(p+t • (h • v),Y) := by simp
  have reg (t) (ht : t∈Icc (0:ℝ) 1) := (paid _ (track t ht) Y).1
  have estimate := norm_sub_frechetTaylor_le_of_contDiffAt (n:=q) (u:=row) (p,Y) (h • (v,0))
    (C*Real.exp (-c*‖Y‖^2)) (fun t ht => by
      rw [path]
      exact ((reg t ht).iteratedFDeriv_right (m:=∞) (by simp)).of_le (by simp))
    (fun t ht => by
      rw [path,material_jet_tower_norm]
      exact (paid _ (track t ht) Y).2 _ (by omega))
  have endpoint : ((p,Y):D₀)+h • (v,0)=(p+h • v,Y) := by simp
  rw [endpoint,norm_smul,Real.norm_eq_abs,abs_of_nonneg hh,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg v),
    mul_pow] at estimate
  have growth := pow_le_pow_left₀ (norm_nonneg v) hv (q+1)
  have absorb := absorb_gaussian_power (q+1) hc ‖Y‖ (norm_nonneg _)
  apply estimate.trans
  calc
    _ = ((C/(q.factorial:ℝ))*h^(q+1))*(‖v‖^(q+1)*Real.exp (-c*‖Y‖^2)) := by ring
    _ ≤ ((C/(q.factorial:ℝ))*h^(q+1))*
        ((1+‖Y‖)^(q+1)*Real.exp (-c*‖Y‖^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right growth (Real.exp_pos _).le) (by positivity)
    _ ≤ ((C/(q.factorial:ℝ))*h^(q+1))*_ := mul_le_mul_of_nonneg_left absorb (by positivity)
    _ = _ := by dsimp [A]; ring

/-- Price of the entire Taylor remainder bought from actual polynomial
coefficients and compact P04 damping. No remainder estimate, derivative
L¹ price or unbounded-offset regularity is assumed. -/
theorem exists_receiver_hermitian_taylor (m q «D» : ℕ) (O K : Set P) (op : IsOpen O)
    (compact : IsCompact K) (inside : K⊆O) (grade shift : J → ℕ)
    (width ratio weight : P → ℝ) (H : P → Mat₀) (ξ : P → StrongDual ℝ X₀)
    (P₀ : J → A₀ → P → Pol₀) (lift : X₀ →L[ℝ] P) (i l : I₀)
    (sw : ContDiffOn ℝ ∞ width O) (sr : ContDiffOn ℝ ∞ ratio O) (swt : ContDiffOn ℝ ∞ weight O)
    (sH : ∀ a b,ContDiffOn ℝ ∞ (fun p => H p a b) O) (sξ : ContDiffOn ℝ ∞ ξ O)
    (symm : ∀ p∈K,(H p).transpose=H p) (positive : ∀ p∈K,(phaseImaginaryWeight (H p)).PosDef)
    (sp : ∀ j a,SmoothCoefficientsOn O (P₀ j a)) (degree : ∀ j a,∀ p∈O,(P₀ j a p).totalDegree≤«D») :
    let E := mixedSlowEnergy lift H ξ width weight (mixedAmplitude grade shift width ratio P₀) i l
    ∃ c>0,∃ A≥0,(∀ p∈K,∀ Y,ContDiffAt ℝ ∞ E (p,Y)) ∧
      ∀ p v : P,∀ Y : X₀,‖v‖≤1+‖Y‖ → ∀ h : ℝ,0≤h →
        (∀ t∈Icc (0:ℝ) 1,p+t • (h • v)∈K) → ∀ j≤m,
          ‖iteratedFDeriv ℝ j E (p+h • v,Y)-frechetTaylor (iteratedFDeriv ℝ j E) q (p,Y) (h • (v,0))‖ ≤
            A*h^(q+1)*Real.exp (-c*‖Y‖^2) := by
  intro E
  obtain ⟨c,hc,C,hC,all⟩ := exists_compact_receiver_energy_jets (q+1+m) «D» O K op compact inside
    grade shift width ratio weight H ξ P₀ lift i l sw sr swt sH sξ symm positive sp degree
  obtain ⟨A,hA,paid⟩ := compact_receiver_taylor_from_jets m q E K c C hc hC.le all
  exact ⟨c/2,by positivity,A,hA,fun p hp Y => (all p hp Y).1,paid⟩

end CompactPrice

section ActualTracks

variable {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
local notation "N₀" => E k
local notation "P₀" => (ℝ × Z) × X₀
local notation:max "Terms" vs:arg => Fin (List.length vs) × Fin 3

/-- The material marks include the independent width ratio, angular
parameter and receiving point. Lifting a physical observation changes
only that last coordinate. -/
def receiverLift : X₀ →L[ℝ] ((ℝ × Z) × X₀) := ContinuousLinearMap.inr ℝ (ℝ × Z) X₀

def ratioReceiverEnergy (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))
    (b weight : Z → ℝ) («D» : ℕ) (i l : I₀) : P₀ × X₀ → ℝ :=
  let raw := fun (u : Terms fs) (a : A₀) (v : P₀) =>
    markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) «D» a u.2 (v.1.2,v.2)
  let width := fun v : P₀ => v.1.1*b v.1.2
  let f := mixedAmplitude (fun u : Terms fs => positiveGrade fs u.1) (fun u => u.2.val) width (fun v => v.1.1) raw
  mixedSlowEnergy receiverLift (fun v => H v.1.2) (fun v => ξ v.1.2) width (fun v => weight v.1.2) f i l

/-- Entire mixed Hermitian remainder for one smooth, already selected
history over a compact material family. The late h is d/b. The track
keeps the original angular mark and moves the receiver to z+dY. -/
theorem exists_marked_receiver_taylor (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    (m q «D» : ℕ) (Ω : Set Z) (O : Set X₀) (opΩ : IsOpen Ω) (op : IsOpen O)
    (K : Set Z) (L : Set X₀) (ck : IsCompact K) (cl : IsCompact L) (ko : K⊆Ω) (lo : L⊆O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (positive : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sb : ContDiffOn ℝ ∞ b Ω) (sw : ContDiffOn ℝ ∞ weight Ω)
    (sf : ∀ f∈fs,SmoothColumnOn Ω f) (i l : I₀) :
    let E := ratioReceiverEnergy basis j μ G frame strength H ξ fs b weight «D» i l
    ∃ c>0,∃ C≥0,∀ p∈K,∀ z Y : X₀,∀ h∈Icc (0:ℝ) 1,b p∈Icc (0:ℝ) 1 →
      (∀ t∈Icc (0:ℝ) 1,z+t • ((h*b p) • Y)∈L) → ∀ k≤m,
        let base : P₀ := ((0,p),z)
        let v : P₀ := ((1,0),b p • Y)
        ‖iteratedFDeriv ℝ k E (((h,p),z+(h*b p) • Y),Y)-
          frechetTaylor (iteratedFDeriv ℝ k E) q (base,Y) (h • (v,0))‖≤
          C*h^(q+1)*Real.exp (-c*‖Y‖^2) := by
  intro E
  let U : Set P₀ := (univ ×ˢ Ω) ×ˢ O
  let K₀ := (Icc (0:ℝ) 1 ×ˢ K) ×ˢ L
  have cc : IsCompact K₀ := (isCompact_Icc.prod ck).prod cl
  have sub : K₀⊆U := fun p hp => ⟨⟨mem_univ _,ko hp.1.2⟩,lo hp.2⟩
  let mark : P₀ →L[ℝ] Z := (ContinuousLinearMap.snd ℝ ℝ Z).comp (ContinuousLinearMap.fst ℝ (ℝ × Z) X₀)
  let time : P₀ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ Z).comp (ContinuousLinearMap.fst ℝ (ℝ × Z) X₀)
  let view : P₀ →L[ℝ] (Z × X₀) := mark.prod (ContinuousLinearMap.snd ℝ (ℝ × Z) X₀)
  have markIn : MapsTo mark U Ω := fun _ h => h.1.2
  have viewIn : MapsTo view U (Ω ×ˢ O) := fun _ h => ⟨h.1.2,h.2⟩
  let grade := fun u : Terms fs => positiveGrade fs u.1
  let shift := fun u : Terms fs => u.2.val
  let rows := fun (u : Terms fs) (a : A₀) (p : P₀) =>
    markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) «D» a u.2 (view p)
  have rs (u a) : SmoothCoefficientsOn U (rows u a) := by
    have reg := markedReceiverRow_regular basis j μ α G frame strength H ξ (fs.get u.1) «D» Ω O op
      phys imm hf ht normal sH symm positive sξ (sf _ (List.get_mem _ _)) a u.2
    exact fun e => (reg e).comp view.contDiff.contDiffOn viewIn
  have mp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Z → V} (h : ContDiffOn ℝ ∞ f Ω) :
      ContDiffOn ℝ ∞ (fun p : P₀ => f (mark p)) U := h.comp mark.contDiff.contDiffOn markIn
  obtain ⟨c,hc,C,hC,_,paid⟩ := exists_receiver_hermitian_taylor m q (n*(«D»+1)) U K₀
    ((isOpen_univ.prod opΩ).prod op) cc sub grade shift (fun p => time p*b (mark p)) time
    (fun p => weight (mark p)) (fun p => H (mark p)) (fun p => ξ (mark p)) rows receiverLift i l
    (time.contDiff.contDiffOn.mul (mp sb)) time.contDiff.contDiffOn (mp sw) (fun a d => mp (sH a d)) (mp sξ)
    (fun p hp => symm _ (ko hp.1.2)) (fun p hp => positive _ (ko hp.1.2)) rs
    (fun _ _ _ _ => rebasePolynomial_degree ..)
  refine ⟨c,hc,C,hC,?_⟩
  intro p hp z Y h hh hb track k hk base v
  have vector : ‖v‖≤1+‖Y‖ := by
    have cost : ‖b p • Y‖≤‖Y‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hb.2
    simp only [v,Prod.norm_mk,norm_one,norm_zero,max_eq_left zero_le_one]
    exact max_le (by linarith [norm_nonneg Y]) (by linarith)
  have path (t : ℝ) : base+t • (h • v)=((t*h,p),z+t • ((h*b p) • Y)) := by
    simp [base,v,Prod.smul_mk,smul_smul,mul_assoc]
  have hit (t) (ht : t∈Icc (0:ℝ) 1) : base+t • (h • v)∈K₀ := by
    rw [path]
    exact ⟨⟨⟨mul_nonneg ht.1 hh.1,(mul_le_of_le_one_left hh.1 ht.2).trans hh.2⟩,hp⟩,track t ht⟩
  have endpt : base+h • v=((h,p),z+(h*b p) • Y) := by simpa only [one_smul,one_mul] using path 1
  have result := paid base v Y vector h hh.1 hit k hk
  rw [endpt] at result
  exact result

end ActualTracks

section PointRead

variable {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
local notation "N₀" => E k
local notation:max "Terms" vs:arg => Fin (List.length vs) × Fin 3

/-- Compute the Hermitian metric through its actual two ambient chart
fields. Complex coordinates are only used to combine the two real
derivatives after the common carrier has been restored. -/
theorem receiver_hermitian_of_channels (H : Mat₀) (ξ : StrongDual ℝ X₀) (z x : X₀) (d : ℝ)
    (hd : 0<d) (symm : H.transpose=H) (F : A₀ → X₀ × X₀ → ℂ)
    (hF : ∀ a,DifferentiableAt ℝ (F a) (x,primaryOffset z d x)) (V : Bool → X₀ → Y₀)
    (same : ∀ im a, (fun y => V im y a) =ᶠ[𝓝 x] fun y => channelRead im (receiverCochannel H ξ z d (F a) y))
    (i l : I₀) :
    (1/2:ℝ)*(inner ℝ (fderiv ℝ (V false) x (e₀ i)) (fderiv ℝ (V false) x (e₀ l))+
      inner ℝ (fderiv ℝ (V true) x (e₀ i)) (fderiv ℝ (V true) x (e₀ l))) =
      receiverEnergyRows H ξ d F x (primaryOffset z d x) i l*Real.exp (-(2*primaryDamping H (primaryOffset z d x))) := by
  let wave := fun a => receiverCochannel H ξ z d (F a)
  have dY : DifferentiableAt ℝ (primaryOffset z d) x :=
    (differentiableAt_id.sub_const z).const_smul d⁻¹
  have reg (a) : DifferentiableAt ℝ (wave a) x :=
    ((differentiableAt_const ((d:ℂ)^2)).mul ((primaryCarrier_smooth H ξ z d).differentiable (by simp) x)).mul
      ((hF a).comp x (differentiableAt_id.prodMk dY))
  have regV (im) : DifferentiableAt ℝ (V im) x := by
    let model := fun y => (EuclideanSpace.equiv A₀ ℝ).symm (fun a => channelRead im (wave a y))
    have eq : V im =ᶠ[𝓝 x] model := by
      filter_upwards [Filter.eventually_all.mpr (fun a => same im a)] with y hy
      exact PiLp.ext hy
    apply DifferentiableAt.congr_of_eventuallyEq _ eq
    exact (EuclideanSpace.equiv A₀ ℝ).symm.differentiableAt.comp x
      (differentiableAt_pi.mpr (fun a => (channelRead im).differentiableAt.comp x (reg a)))
  have read (im a t) : fderiv ℝ (V im) x (e₀ t) a=channelRead im (fderiv ℝ (wave a) x (e₀ t)) := by
    let «π» : Y₀ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : A₀ => ℝ) a
    have lin : fderiv ℝ (fun y => «π» (V im y)) x=«π».comp (fderiv ℝ (V im) x) :=
      («π».hasFDerivAt.comp x (regV im).hasFDerivAt).fderiv
    have part : fderiv ℝ (fun y => channelRead im (wave a y)) x=(channelRead im).comp (fderiv ℝ (wave a) x) :=
      ((channelRead im).hasFDerivAt.comp x (reg a).hasFDerivAt).fderiv
    exact congrArg (fun L : X₀ →L[ℝ] ℝ => L (e₀ t)) (lin.symm.trans ((same im a).fderiv_eq.trans part))
  have actual := receiver_hermitian H ξ z x d hd symm F hF i l
  simp only [PiLp.inner_apply,Real.inner_apply,read,← Finset.sum_add_distrib]
  simpa only [channelRead,Complex.reCLM_apply,Complex.imCLM_apply,mul_comm,wave] using actual

/-- On a moving-material fiber the lifted derivative only changes x.
Consequently the Hermitian model bought before selecting the site is the
same model computed by differentiating the actual reconstructed fields. -/
theorem ratioReceiverEnergy_fiber (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    («D» : ℕ) (h : ℝ) (p : Z) (x Y : X₀) (i l : I₀) :
    let zeta := ((h,p),x)
    let P := fun (u : Terms fs) (a : A₀) (w : (ℝ × Z) × X₀) =>
      markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) «D» a u.2 (w.1.2,w.2)
    let width := fun w : (ℝ × Z) × X₀ => w.1.1*b w.1.2
    let ratio := fun w : (ℝ × Z) × X₀ => w.1.1
    let grade := fun u : Terms fs => positiveGrade fs u.1
    let shift := fun u : Terms fs => u.2.val
    let F := mixedAmplitude grade shift width ratio P
    let localF := receiverAmplitude grade shift (h*b p) h (fun u a y => P u a ((h,p),y))
    (∀ a,DifferentiableAt ℝ (F a) (zeta,Y)) →
      ratioReceiverEnergy basis j μ G frame strength H ξ fs b weight «D» i l (zeta,Y)=
        weight p*receiverEnergyRows (H p) (ξ p) (h*b p) localF x Y i l*
          Real.exp (-(2*primaryDamping (H p) Y)) := by
  intro zeta P width ratio grade shift F localF hF
  have fiber (v : X₀ × X₀) : zeta+receiverLift (v.1-x)=((h,p),v.1) := by simp [receiverLift,zeta]
  have eq (a) : (fun t : X₀ × X₀ => F a (zeta+receiverLift (t.1-x),t.2))=localF a := by
    funext t
    rw [fiber]
    rfl
  have vel (a i) := mixedSlowVelocity_read receiverLift (fun w : (ℝ × Z) × X₀ => H w.1.2)
    (fun w => ξ w.1.2) width (F a) zeta x Y i (hF a)
  simp_rw [eq] at vel
  change mixedSlowEnergy receiverLift (fun w : (ℝ × Z) × X₀ => H w.1.2)
    (fun w => ξ w.1.2) width (fun w => weight w.1.2) F i l (zeta,Y) = _
  simp only [mixedSlowEnergy,vel,receiverEnergyRows] <;> rfl

/-- Evaluating every raw coefficient at the finite table and replacing it
with its normalized material entry is exact at every physical offset.
The cap controls the column before the extra direction derivative. -/
theorem material_column_physical_read (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (vs : List Col₀) (p : Z)
    (hs : (H p).transpose=H p) (hp : (phaseImaginaryWeight (H p)).PosDef)
    («D» : ℕ) (b d : ℝ) (hb : 0<b) (hd : 0<d) (z : X₀)
    (listEq : fs.map (fun f => f p)=normalizeHistory (b:ℂ) vs)
    (degree : ∀ u : Fin vs.length, ∀ a,(vs.get u a).totalDegree≤«D») :
    let rows := fun (u : Terms fs) a y => markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) «D» a u.2 (p,y)
    let F := receiverAmplitude (fun u : Terms fs => positiveGrade fs u.1) (fun u => u.2.val) d (d/b) rows
    ∀ im a x,reconstructedPosition j μ G (covectorChannel im (pulledPrimary (H p) hs hp (ξ p) z d vs))
      frame strength x a = channelRead im (receiverCochannel (H p) (ξ p) z d (F a) x) := by
  intro rows F im a x
  have len : fs.length=vs.length := by
    simpa only [List.length_map,normalizeHistory_length] using congrArg List.length listEq
  let e := finCongr len
  have slot (u : Fin fs.length) : (fs.get u) p=(b:ℂ)^positiveGrade fs u • vs.get (e u) := by
    have mapped : (fs.get u) p=(normalizeHistory (b:ℂ) vs).get
        ⟨(e u).val,by simpa using (e u).isLt⟩ := by
      have h := congrArg (fun xs : List Col₀ => xs[u.val]?) listEq
      have lt₁ : u.val < (fs.map (fun f => f p)).length := by simpa using u.isLt
      have lt₂ : u.val < (normalizeHistory (b:ℂ) vs).length := by simpa [len] using u.isLt

      rw [List.getElem?_eq_getElem lt₁,List.getElem?_eq_getElem lt₂,List.getElem_map] at h
      exact Option.some.inj h
    have sameGrade : positiveGrade fs u=positiveGrade vs (e u) := by
      exact congrArg (fun k : ℕ => k-1-u.val) len
    rw [sameGrade]
    exact mapped.trans (normalizeHistory_get (b:ℂ) vs (e u))
  rw [nativeReceiver_position basis j μ G frame strength (H p) hs hp (ξ p) z x d hd vs im a]
  apply congrArg (channelRead im)
  apply congrArg (fun t => (d:ℂ)^2*primaryCarrier (H p) (ξ p) z d x*t)
  unfold F receiverAmplitude
  rw [Fintype.sum_prod_type]
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro s _
  let P := nativeReceiverPolynomial basis j μ G frame strength (H p) (ξ p) x a (vs.get (e u)) s
  have valid : P.totalDegree≤«D»+1 :=
    receiverPolynomial_degree (physicalStressArrays j G (nativeAmbientRows basis j μ G frame strength) (ξ p))
      (H p) (tangentialReceiver μ G) x a «D» (vs.get (e u)) (degree (e u)) s
  have read := eval_rebased_original_offset («D»+1) (H p) hs hp z x d P valid
  have sameGrade : positiveGrade vs (e u)=positiveGrade fs u := by
    exact congrArg (fun k : ℕ => k-1-u.val) len.symm
  dsimp only [rows,markedReceiverRow]
  rw [slot,sameGrade]
  refine (congrArg (fun v : ℂ => (d:ℂ)^(positiveGrade fs u + s.val)*v) read.symm).trans ?_
  exact native_receiver_divided_width (physicalStressArrays j G (nativeAmbientRows basis j μ G frame strength) (ξ p))
    (H p) (tangentialReceiver μ G) x a (vs.get (e u)) d b hb (positiveGrade fs u) s
    (normalizedPhysicalMatrix (H p)) («D»+1) (fun i => (primaryOffset z d x i:ℂ))

end PointRead

section NativeConsumer

variable {P J : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype J]

/-- No differentiation on the polynomial type is needed: the finite
Cartesian box gives the literal evaluation on the entire source guard. -/
theorem mixedAmplitude_smoothOn («D» : ℕ) (O : Set P) (grade shift : J → ℕ)
    (width ratio : P → ℝ) (rows : J → A₀ → P → Pol₀) (sw : ContDiffOn ℝ ∞ width O)
    (sr : ContDiffOn ℝ ∞ ratio O) (sp : ∀ i a,SmoothCoefficientsOn O (rows i a))
    (degree : ∀ i a,∀ p∈O,(rows i a p).totalDegree≤«D») (a : A₀) :
    ContDiffOn ℝ ∞ (mixedAmplitude grade shift width ratio rows a) (O ×ˢ univ) := by
  let U := O ×ˢ (univ : Set X₀)
  have fst {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : P → V}
      (h : ContDiffOn ℝ ∞ f O) : ContDiffOn ℝ ∞ (fun q : P × X₀ => f q.1) U :=
    h.comp contDiffOn_fst (fun _ hp => hp.1)
  have coord (l : I₀) : ContDiffOn ℝ ∞ (fun q : P × X₀ => (q.2 l:ℂ)) U :=
    (Complex.ofRealCLM.comp ((PiLp.proj 2 (fun _ : I₀ => ℝ) l).comp
      (ContinuousLinearMap.snd ℝ P X₀))).contDiff.contDiffOn
  apply ContDiffOn.sum (s := Finset.univ)
  intro i _
  apply (((Complex.ofRealCLM.contDiff.comp_contDiffOn (fst sr)).pow _).mul
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn (fst sw)).pow _)).mul
  let model := fun q : P × X₀ => ∑ b : I₀ → Fin («D»+1),
    (rows i a q.1).coeff (boundedMomentExponent «D» b)*∏ l,(q.2 l:ℂ)^(b l).val
  have mon (b : I₀ → Fin («D»+1)) (s : Finset I₀) :
      ContDiffOn ℝ ∞ (fun q : P × X₀ => ∏ l∈s,(q.2 l:ℂ)^(b l).val) U := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (contDiffOn_const (s:=U) (c:=(1:ℂ)) : ContDiffOn ℝ ∞ _ U)
    | insert l s off ih => simpa only [Finset.prod_insert off] using ((coord l).pow (b l).val).mul ih
  have sm : ContDiffOn ℝ ∞ model U := ContDiffOn.sum (s := Finset.univ) (fun b _ => (fst (sp i a _)).mul (mon b Finset.univ))
  exact sm.congr (fun q h => eval_physical_box «D» _ (degree i a q.1 h.1) _)

variable {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
local notation "N₀" => E k
local notation "P₀" => (ℝ × Z) × X₀
local notation:max "Terms" vs:arg => Fin (List.length vs) × Fin 3

/-- The compact Taylor price is for the original Gram of the two
reconstructed positions. The only reading premise at the elected site
is equality of its normalized transport list, supplied by
`materialCoefficients_same_physical_wave`, together with the finite
polynomial cap from that transport. -/
theorem same_material_receiver_hermitian (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    («D» : ℕ) (Ω : Set Z) (O : Set X₀) (opΩ : IsOpen Ω) (op : IsOpen O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (positive : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sb : ContDiffOn ℝ ∞ b Ω) (sf : ∀ f∈fs,SmoothColumnOn Ω f)
    (p : Z) (hp : p∈Ω) (z x : X₀) (hx : x∈O) (h : ℝ) (hh : 0<h) (hb : 0<b p)
    (vs : List Col₀) (same : fs.map (fun f => f p)=normalizeHistory (b p:ℂ) vs)
    (bound : ∀ u : Fin vs.length,∀ a,(vs.get u a).totalDegree≤«D») (i l : I₀) :
    let d := h*b p
    let f := pulledPrimary (H p) (symm p hp) (positive p hp) (ξ p) z d vs
    let V := fun im => reconstructedPosition j μ G (covectorChannel im f) frame strength
    ratioReceiverEnergy basis j μ G frame strength H ξ fs b weight «D» i l (((h,p),x),primaryOffset z d x)=
      weight p*((1/2:ℝ)*(inner ℝ (fderiv ℝ (V false) x (e₀ i)) (fderiv ℝ (V false) x (e₀ l))+
        inner ℝ (fderiv ℝ (V true) x (e₀ i)) (fderiv ℝ (V true) x (e₀ l)))) := by
  intro d f V
  let A := fun (u : Terms fs) a (w : P₀) =>
    markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) «D» a u.2 (w.1.2,w.2)
  let width := fun v : P₀ => v.1.1*b v.1.2
  let ratio := fun v : P₀ => v.1.1
  let grade := fun u : Terms fs => positiveGrade fs u.1
  let shift := fun u : Terms fs => u.2.val
  let F := mixedAmplitude grade shift width ratio A
  let fiber := receiverAmplitude grade shift d h (fun u a y => A u a ((h,p),y))
  let Y := primaryOffset z d x
  let U : Set P₀ := (univ ×ˢ Ω) ×ˢ O
  let v : P₀ := ((h,p),x)
  have openU : IsOpen U := (isOpen_univ.prod opΩ).prod op
  have g (u : Terms fs) (a) : SmoothCoefficientsOn U (A u a) := by
    have reg := markedReceiverRow_regular basis j μ α G frame strength H ξ (fs.get u.1) «D» Ω O op phys imm hf ht normal
      sH symm positive sξ (sf (fs.get u.1) (List.get_mem fs u.1)) a u.2
    let view : P₀ → Z × X₀ := fun t => (t.1.2,t.2)
    have hv : ContDiff ℝ ∞ view := (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
    exact fun e => (reg e).comp hv.contDiffOn (fun t ht => ⟨ht.1.2,ht.2⟩)
  have sw : ContDiffOn ℝ ∞ width U := (contDiff_fst.comp contDiff_fst).contDiffOn.mul
    (sb.comp (contDiff_snd.comp contDiff_fst).contDiffOn (fun _ h => h.1.2))
  have hF (a) : DifferentiableAt ℝ (F a) (v,Y) :=
    ((mixedAmplitude_smoothOn (n*(«D»+1)) U grade shift width ratio A sw (contDiff_fst.comp contDiff_fst).contDiffOn
      g (fun _ _ _ _ => rebasePolynomial_degree ..) a).contDiffAt
      ((openU.prod isOpen_univ).mem_nhds ⟨⟨⟨mem_univ _,hp⟩,hx⟩,mem_univ _⟩)).differentiableAt (by simp)
  have hFiber (a) : DifferentiableAt ℝ (fiber a) (x,Y) := by
    let chart : X₀ × X₀ → P₀ × X₀ := fun w => (((h,p),w.1),w.2)
    have dc : DifferentiableAt ℝ chart (x,Y) := by fun_prop
    have pulled : DifferentiableAt ℝ ((F a) ∘ chart) (x,Y) :=
      DifferentiableAt.comp (x,Y) (show DifferentiableAt ℝ (F a) (chart (x,Y)) from hF a) dc
    exact pulled
  have widthEq : d/b p=h := by dsimp [d]; field_simp [hb.ne']
  have reading := material_column_physical_read basis j μ G frame strength H ξ fs vs p (symm p hp)
    (positive p hp) «D» (b p) d hb (mul_pos hh hb) z same bound
  rw [widthEq] at reading
  have eq := receiver_hermitian_of_channels (H p) (ξ p) z x d (mul_pos hh hb) (symm p hp) fiber hFiber V
    (fun im a => Filter.Eventually.of_forall (reading im a)) i l
  have pull := ratioReceiverEnergy_fiber basis j μ G frame strength H ξ fs b weight «D» h p x Y i l hF
  calc
    _ = weight p*receiverEnergyRows (H p) (ξ p) d fiber x Y i l*Real.exp (-(2*primaryDamping (H p) Y)) := pull
    _ = _ := by rw [eq]; ring

end NativeConsumer

section Registered

variable {Z S τ κ ν : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [Fintype τ] [Fintype κ] [Fintype ν] [DecidableEq ν] {k : ℕ}
local notation "N₀" => E k
local notation "P₀" => (ℝ × Z) × X₀

/-- Consume the actual normalized finite transport from one early invertible
minor. Its real/imaginary primary columns and every positive order are
purchased together before h. The whitened arrays have their own open
domain; the receiving physical map is evaluated in its original chart. -/
theorem registered_receiver_hermitian_price (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (Ω : Set Z) (O V : Set X₀) (opΩ : IsOpen Ω) (op : IsOpen O) (opV : IsOpen V)
    (K : Set Z) (Kx : Set X₀) (ck : IsCompact K) (cx : IsCompact Kx) (ko : K⊆Ω) (xo : Kx⊆O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (center : Z → X₀)
    (car conn : Z → X₀ → Matrix κ I₀ ℂ) (dir : Z → I₀ → X₀ → Matrix κ I₀ ℂ)
    (probe : Matrix ν κ ℂ) (cols : Matrix I₀ ν ℂ)
    (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → I₀ → ℂ) (U : Z → Matrix I₀ (Fin 2) ℂ)
    (b weight : Z → ℝ) (order m q : ℕ) (i l : I₀)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sc : ContDiffOn ℝ ∞ center Ω) (inc : MapsTo center Ω V)
    (sC : ∀ a j,ContDiffOn ℝ ∞ (fun z : Z × X₀ => car z.1 z.2 a j) (Ω ×ˢ V))
    (sΓ : ∀ a j,ContDiffOn ℝ ∞ (fun z : Z × X₀ => conn z.1 z.2 a j) (Ω ×ˢ V))
    (sD : ∀ i a j,ContDiffOn ℝ ∞ (fun z : Z × X₀ => dir z.1 i z.2 a j) (Ω ×ˢ V))
    (sL : ∀ a j,ContDiffOn ℝ ∞ (fun z => L z a j) Ω) (sB : ∀ i,ContDiffOn ℝ ∞ (fun z => B z i) Ω)
    (sU : ∀ i a,ContDiffOn ℝ ∞ (fun z => U z i a) Ω) (sb : ContDiffOn ℝ ∞ b Ω)
    (sw : ContDiffOn ℝ ∞ weight Ω) (pivot : ∀ z∈Ω,(probe*(Complex.I • car z (center z))*cols).det≠0)
    (gram : ∀ z∈Ω,(twoColumnGram (U z)).PosDef)
    (divisor : ∀ z∈Ω,∀ u≤3*order+n,∀ v≤3*order+n,
      ((u:ℝ)+1)*spectralPlus (gramCross (U z)) (gramDet (U z))+
        ((v:ℝ)+1)*spectralMinus (gramCross (U z)) (gramDet (U z))≠0) :
    let wh := fun v => whitenedHessian (H v)
    let Q := fun v => nativeMaterialOperator 1 (wh v) (center v) (car v) (conn v) (dir v) (b v:ℂ)
    let R := fun v => pivotComplement probe cols (Complex.I • car v (center v))
    let fs := materialCoefficients Q R L B 1 U (fun v => (b v:ℂ)) order
    let E := ratioReceiverEnergy basis j μ G frame strength H ξ fs b weight (3*order) i l
    (∀ p,fs.map (fun f => f p) = normalizeHistory (b p:ℂ)
      (transportCoefficients (stressOperators 1 (wh p) (center p) (car p) (conn p) (dir p))
        (Complex.I • car p (center p)) (L p) (B p) 1 (U p) order (R p))) ∧
    ∃ c>0,∃ C≥0,∀ p∈K,∀ z Y : X₀,∀ h∈Icc (0:ℝ) 1,b p∈Icc (0:ℝ) 1 →
      (∀ t∈Icc (0:ℝ) 1,z+t • ((h*b p) • Y)∈Kx) → ∀ j≤m,
        ‖iteratedFDeriv ℝ j E (((h,p),z+(h*b p) • Y),Y)-
          frechetTaylor (iteratedFDeriv ℝ j E) q ((((0,p),z):P₀),Y) (h • (((1,0),b p • Y),0))‖ ≤
          C*h^(q+1)*Real.exp (-c*‖Y‖^2) := by
  intro wh Q R fs E
  have sf := native_material_coefficients_smoothOn Ω V opΩ opV order 1 zero_lt_one wh center car conn dir
    probe cols L B U (fun p => (b p:ℂ)) (whitenedHessian_material_entries H Ω sH symm pos)
    sc inc sC sΓ sD sL sB sU (Complex.ofRealCLM.contDiff.comp_contDiffOn sb) pivot gram divisor
  exact ⟨fun p => materialCoefficients_same_physical_wave 1 wh center car conn dir R L B U _ order p,
    exists_marked_receiver_taylor basis j μ α G frame strength H ξ fs b weight m q (3*order) Ω O opΩ op
      K Kx ck cx ko xo phys imm hf ht normal sH sξ symm pos sb sw (sf order le_rfl) i l⟩

/-- The cap 3·order in the registered purchase applies to each slot of
the very transport history furnished by the ordinary pencil theorem. -/
theorem receiver_transport_cap (vs : List Col₀) (graded : GradedCoefficients vs) (s : ℕ)
    (count : vs.length≤s+1) (u : Fin vs.length) (a : I₀) : (vs.get u a).totalDegree≤3*s := by
  induction vs generalizing s with
  | nil => exact Fin.elim0 u
  | cons v vs ih =>
    have room : vs.length≤s := by simpa only [List.length_cons,Nat.add_le_add_iff_right] using count
    refine Fin.cases ?_ (fun t => ?_) u
    · exact (graded.1 a).trans (Nat.mul_le_mul_left 3 room)
    · exact ih graded.2 s (room.trans (Nat.le_succ _)) t

end Registered

section OriginalMeasure

variable {Θ V : Type*} [MeasurableSpace Θ] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Integrating the charged joint jet on the original finite material
measure preserves its actual mass. The offset Gaussian is Bochner
integrable on the native chart. No probability replacement or change of
the signed intensity is implicit. -/
theorem receiver_jet_original_measure (law : Measure Θ) [IsFiniteMeasure law]
    (err : Θ → X₀ → V) (A c h : ℝ) (m : ℕ) (hc : 0<c)
    (measureRows : ∀ Y,AEStronglyMeasurable (fun θ => err θ Y) law)
    (row : ∀ Y,∀ᵐ θ ∂law,‖err θ Y‖≤A*h^(m+1)*Real.exp (-c*‖Y‖^2)) :
    (∀ Y,Integrable (fun θ => err θ Y) law ∧
      ‖∫ θ,err θ Y ∂law‖≤law.real univ*(A*h^(m+1))*Real.exp (-c*‖Y‖^2)) ∧
      Integrable (fun Y : X₀ => law.real univ*(A*h^(m+1))*Real.exp (-c*‖Y‖^2)) := by
  constructor
  · intro Y
    refine ⟨(integrable_const _).mono' (measureRows Y) (row Y),?_⟩
    have charge := norm_integral_le_of_norm_le_const (μ:=law) (row Y)
    simpa [Measure.real,mul_assoc,mul_comm,mul_left_comm] using charge
  · exact (integrable_floor_gaussian n hc).const_mul _

end OriginalMeasure
end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
