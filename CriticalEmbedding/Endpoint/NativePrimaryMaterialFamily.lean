import CriticalEmbedding.Endpoint.NativeMaterialReceiverJets
import CriticalEmbedding.Endpoint.NativeWhitenedMaterial
import CriticalEmbedding.Endpoint.ReconstructedGaussianPlacement

/-!
# Native compact material families before angular discretization

The receiver Taylor coefficients form a finite polynomial menu. The two
positive-width positions of the actual moving Riesz reconstruction are
placed on a common open tube over the original material parameters.
The two constructions use the same normalized list and phase. The exact
positive-width placement keeps the receiver jet and the cutoff derivative.
-/
noncomputable section
open Module (Basis)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Matrix MvPolynomial Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Matrix MatrixOrder ComplexOrder ComplexConjugate Classical
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Endpoint.GaussianPrimary
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1600000

variable {n : ℕ}
local notation "X₀" => E n
local notation "Y₀" => E (criticalDim n)
local notation "I₀" => Fin n
local notation "A₀" => Fin (criticalDim n)
local notation "Mat₀" => Matrix I₀ I₀ ℂ
local notation "Pol₀" => MvPolynomial I₀ ℂ
local notation "Col₀" => Fin n → Pol₀
local notation "coord" => EuclideanSpace.equiv I₀ ℝ
local notation "Pos₀" => {d : ℝ // 0<d}

section GlobalExtension

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- A preselected material buffer for the whole compact family. Its
plateau is open, so all derivatives at all marked parameters agree. -/
structure NativeMaterialBuffer (K O : Set Z) where
  cutoff : Z → ℝ
  smooth : ContDiff ℝ ∞ cutoff
  compact : HasCompactSupport cutoff
  supported : tsupport cutoff⊆O
  body : Set Z
  openBody : IsOpen body
  includes : K⊆body
  plateau : EqOn cutoff (fun _ => 1) body

theorem exists_nativeMaterialBuffer (K O : Set Z) (ck : IsCompact K) (op : IsOpen O) (inside : K⊆O) :
    Nonempty (NativeMaterialBuffer K O) := by
  obtain ⟨χ,V,s,c,h,_,v,k,one⟩ := Smoothing.exists_buffer_cutoff ck op inside
  exact ⟨⟨χ,s,c,h,V,v,k,one⟩⟩

namespace NativeMaterialBuffer
variable {K O : Set Z} (T : NativeMaterialBuffer K O)

theorem body_in : T.body⊆O := by
  intro x hx
  apply T.supported
  apply subset_tsupport
  change T.cutoff x≠0
  rw [T.plateau hx]
  exact one_ne_zero

def extend {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Z → V) (z : Z) : V :=
  T.cutoff z • f z

theorem extend_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (op : IsOpen O)
    (f : Z → V) (sf : ContDiffOn ℝ ∞ f O) : ContDiff ℝ ∞ (T.extend f) :=
  ground_cut_extension O op f sf T.cutoff T.smooth T.supported

theorem extend_germ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Z → V) {z : Z} (hz : z∈T.body) :
    T.extend f =ᶠ[𝓝 z] f :=
  by
    filter_upwards [T.openBody.mem_nhds hz] with p hp
    simp only [extend,T.plateau hp,one_smul]

/-- Only a local positive buffer width is inverted. Width zero is outside
the active material guard. The global continuation need not be inverted. -/
def ratio (b : Z → ℝ) (p : ℝ × Z) : ℝ := p.1*T.extend (fun z => (b z)⁻¹) p.2

theorem ratio_smooth (op : IsOpen O) (b : Z → ℝ) (sb : ContDiffOn ℝ ∞ b O)
    (positive : ∀ p∈O,0<b p) : ContDiff ℝ ∞ (T.ratio b) :=
  contDiff_fst.mul ((T.extend_smooth op _ (sb.inv fun z hz => (positive z hz).ne')).comp contDiff_snd)

theorem ratio_read (b : Z → ℝ) {p : Z} (hp : p∈T.body) (d : ℝ) : T.ratio b (d,p)=d/b p := by
  rw [ratio,(T.extend_germ (fun z => (b z)⁻¹) hp).self_of_nhds,div_eq_mul_inv]

end NativeMaterialBuffer
end GlobalExtension

section TaylorMark

variable {Z J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [Fintype J]

/-- Joint smoothness of the true spatial Taylor row, at the moving
geometric center. The derivation differentiates in the receiver variable
first and retains every center and angular derivative in the outer mark. -/
theorem frozen_material_polynomial_smooth («D» k : ℕ) (Ω : Set Z) (O : Set X₀)
    (opΩ : IsOpen Ω) (op : IsOpen O) (P : Z × X₀ → Pol₀) (reg : SmoothCoefficientsOn (Ω ×ˢ O) P)
    (z : Z → X₀) (sz : ContDiffOn ℝ ∞ z Ω) (fits : MapsTo z Ω O) :
    SmoothCoefficientsOn Ω (fun p => frozenRow «D» k (fun x => P (p,x)) (z p)) := by
  apply SmoothCoefficientsOn.sum Finset.univ
  intro b _
  apply (SmoothCoefficientsOn.const _).mul
  exact entryTaylor_material_smoothOn Ω O opΩ op (fun t => (P t).coeff (boundedMomentExponent «D» b)) (reg _)
    z sz fits k

/-- Number the already fixed finite slots. Each numbered slot retains
the very same raw transport row, physical shift, Taylor order and
rectangular monomial as before numbering. -/
abbrev NativeFrozenSlot (J : Type*) (n «D» q : ℕ) := FrozenSlot J n q (n*«D»+q)

def nativeSlotGrade («D» q : ℕ) (shift : J → ℕ) (u : Fin (Fintype.card (NativeFrozenSlot J n «D» q))) : ℕ :=
  frozenGrade shift ((Fintype.equivFin (NativeFrozenSlot J n «D» q)).symm u)

def nativeSlotPowers («D» q : ℕ) (u : Fin (Fintype.card (NativeFrozenSlot J n «D» q))) (l : I₀) : ℕ :=
  frozenPower ((Fintype.equivFin (NativeFrozenSlot J n «D» q)).symm u) l

/-- This coefficient stores (d/b) to the transport grade. The physical
width powers for the direction and connection and the receiver Taylor
power are the grades of the polynomial mark itself. -/
def nativeTaylorCoefficient (q «D» : ℕ) (P : J → A₀ → Z × X₀ → Pol₀)
    (z : Z → X₀) (p : Z) (u : NativeFrozenSlot J n «D» q) (a : A₀) : ℂ :=
  frozenCoefficient q «D» (fun i a x => P i a (p,x)) (z p) u a

theorem nativeTaylorCoefficient_smooth (q «D» : ℕ) (Ω : Set Z) (O : Set X₀)
    (opΩ : IsOpen Ω) (op : IsOpen O) (P : J → A₀ → Z × X₀ → Pol₀)
    (reg : ∀ i a,SmoothCoefficientsOn (Ω ×ˢ O) (P i a))
    (z : Z → X₀) (sz : ContDiffOn ℝ ∞ z Ω) (fits : MapsTo z Ω O)
    (u : NativeFrozenSlot J n «D» q) (a : A₀) :
    ContDiffOn ℝ ∞ (fun p => nativeTaylorCoefficient q «D» P z p u a) Ω :=
  frozen_material_polynomial_smooth «D» u.1.2.val Ω O opΩ op _ (reg _ _) z sz fits _

def materialHessianPart (H : Z → Mat₀) (read : ℂ →L[ℝ] ℝ) (p : Z) : X₀ →L[ℝ] X₀ →L[ℝ] ℝ :=
  markHessianForm (H p) coord read

theorem materialHessianPart_smooth (H : Z → Mat₀) (read : ℂ →L[ℝ] ℝ) (Ω : Set Z)
    (sH : ∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) Ω) : ContDiffOn ℝ ∞ (materialHessianPart H read) Ω := by
  have reg : ContDiffOn ℝ ∞ H Ω := contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (sH i)
  unfold materialHessianPart markHessianForm materialPhaseBilinear
  fun_prop

/-- One global material mark. The model coordinate is the independent
ratio h and its physical width is h·b. This allows the compact purchase
to remain on h∈[0,1] even when b is small. -/
def globalNativeTaylorMark (q «D» : ℕ) {K Ω : Set Z} (T : NativeMaterialBuffer K Ω)
    (P : J → A₀ → Z × X₀ → Pol₀) (z : Z → X₀) (grade : J → ℕ)
    (b weight : Z → ℝ) (ξ : Z → StrongDual ℝ X₀) (H : Z → Mat₀) (p : ℝ × Z) :
    PolynomialMark (Fin (Fintype.card (NativeFrozenSlot J n «D» q))) n (criticalDim n) :=
  let part (im : Bool) (u : Fin (Fintype.card (NativeFrozenSlot J n «D» q))) :=
    let v := (Fintype.equivFin (NativeFrozenSlot J n «D» q)).symm u
    p.1^(grade v.1.1) • T.extend (fun m => (WithLp.toLp 2
      (fun a : A₀ => channelRead im (nativeTaylorCoefficient q «D» P z m v a)) : Y₀)) p.2
  ⟨p.1*T.extend b p.2,T.extend weight p.2,T.extend ξ p.2,
    T.extend (materialHessianPart H Complex.imCLM) p.2,T.extend (materialHessianPart H Complex.reCLM) p.2,
    part false,part true⟩

theorem globalNativeTaylorMark_smooth (q «D» : ℕ) (K Ω : Set Z) (O : Set X₀)
    (opΩ : IsOpen Ω) (op : IsOpen O) (T : NativeMaterialBuffer K Ω)
    (P : J → A₀ → Z × X₀ → Pol₀) (reg : ∀ i a,SmoothCoefficientsOn (Ω ×ˢ O) (P i a))
    (z : Z → X₀) (sz : ContDiffOn ℝ ∞ z Ω) (fits : MapsTo z Ω O) (grade : J → ℕ)
    (b weight : Z → ℝ) (ξ : Z → StrongDual ℝ X₀) (H : Z → Mat₀)
    (sb : ContDiffOn ℝ ∞ b Ω) (sw : ContDiffOn ℝ ∞ weight Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (sH : ∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) Ω) :
    PolynomialMarkSmooth (globalNativeTaylorMark q «D» T P z grade b weight ξ H) := by
  have lift {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Z → V) (hf : ContDiffOn ℝ ∞ f Ω) :=
    (T.extend_smooth opΩ f hf).comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × Z → Z))
  have part (im : Bool) (u : NativeFrozenSlot J n «D» q) :
      ContDiffOn ℝ ∞ (fun m => (WithLp.toLp 2
        (fun a : A₀ => channelRead im (nativeTaylorCoefficient q «D» P z m u a)) : Y₀)) Ω := by
    apply (EuclideanSpace.equiv A₀ ℝ).symm.contDiff.comp_contDiffOn
    exact contDiffOn_pi.mpr (fun a => (channelRead im).contDiff.comp_contDiffOn
      (nativeTaylorCoefficient_smooth q «D» Ω O opΩ op P reg z sz fits u a))
  refine ⟨contDiff_fst.mul (lift b sb),lift weight sw,lift ξ sξ,
    lift _ (materialHessianPart_smooth H _ Ω sH),lift _ (materialHessianPart_smooth H _ Ω sH),?_,?_⟩
  · intro u
    exact (contDiff_fst.pow _).smul (lift _ (part false _))
  · intro u
    exact (contDiff_fst.pow _).smul (lift _ (part true _))

/-- A genuine material menu selected before width and angle, with its
damping floor inherited from the original P04 Hessian on K. -/
theorem exists_globalNativeTaylorMenu (q «D» : ℕ) (K Ω : Set Z) (O : Set X₀)
    (ck : IsCompact K) (ko : K⊆Ω) (opΩ : IsOpen Ω) (op : IsOpen O)
    (P : J → A₀ → Z × X₀ → Pol₀) (reg : ∀ i a,SmoothCoefficientsOn (Ω ×ˢ O) (P i a))
    (z : Z → X₀) (sz : ContDiffOn ℝ ∞ z Ω) (fits : MapsTo z Ω O) (grade shift : J → ℕ)
    (b weight : Z → ℝ) (ξ : Z → StrongDual ℝ X₀) (H : Z → Mat₀)
    (sb : ContDiffOn ℝ ∞ b Ω) (sw : ContDiffOn ℝ ∞ weight Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (sH : ∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) Ω)
    (symm : ∀ p∈K,(H p).transpose=H p) (pos : ∀ p∈K,(phaseImaginaryWeight (H p)).PosDef)
    (χ : X₀ → ℝ) (sχ : ContDiff ℝ ∞ χ) (cχ : HasCompactSupport χ) :
    ∃ T : NativeMaterialBuffer K Ω,
      ∃ A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot J n «D» q))) (ℝ × Z) n,
        A.mark = globalNativeTaylorMark q «D» T P z grade b weight ξ H ∧
        A.parameters = Icc (0:ℝ) 1 ×ˢ K ∧ A.cutoff=χ ∧ A.coordinate=frozenCoordinate ∧
        A.grade=nativeSlotGrade (n:=n) «D» q shift ∧ A.powers=nativeSlotPowers (J:=J) «D» q := by
  obtain ⟨T⟩ := exists_nativeMaterialBuffer K Ω ck opΩ ko
  let raw := globalNativeTaylorMark q «D» T P z grade b weight ξ H
  have regular := globalNativeTaylorMark_smooth q «D» K Ω O opΩ op T P reg z sz fits grade b weight ξ H sb sw sξ sH
  let K₀ := Icc (0:ℝ) 1 ×ˢ K
  have compact : IsCompact K₀ := isCompact_Icc.prod ck
  obtain ⟨c,hc,fee⟩ := exists_spatialGaussian_floor raw regular K₀ compact (by
    intro p hp y hy
    change 0 < (T.extend (materialHessianPart H Complex.imCLM) p.2) y y
    rw [(T.extend_germ _ (T.includes hp.2)).self_of_nhds]
    exact markHessianForm_definite _ coord (symm _ hp.2) (pos _ hp.2) y hy)
  exact ⟨T,⟨raw,regular,χ,cχ,sχ,frozenCoordinate,nativeSlotGrade (n:=n) «D» q shift,nativeSlotPowers (J:=J) «D» q,
    K₀,compact,c,hc,fee⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

end TaylorMark

section ForwardPolynomial

variable {Z J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [Fintype J]

/-- At each original material point the complex forward reading of the
two real coefficient arrays is the same normalized finite Taylor sum.
Both the Hessian form and the unmodified frequency are available on
the plateau; the grade-zero evaluation takes no inverse phase rotation. -/
theorem nativeTaylorMark_forward (q «D» : ℕ) {K Ω : Set Z} (T : NativeMaterialBuffer K Ω)
    (P : J → A₀ → Z × X₀ → Pol₀) (z : Z → X₀) (grade shift : J → ℕ)
    (b weight : Z → ℝ) (ξ : Z → StrongDual ℝ X₀) (H : Z → Mat₀)
    (p : Z) (hp : p∈T.body) (h : ℝ) (y : X₀) (a : A₀) :
    let M := globalNativeTaylorMark q «D» T P z grade b weight ξ H (h,p)
    let U := M.polynomial frozenCoordinate (nativeSlotGrade (n:=n) «D» q shift) (nativeSlotPowers (J:=J) «D» q) M.realCoeff y
    let V := M.polynomial frozenCoordinate (nativeSlotGrade (n:=n) «D» q shift) (nativeSlotPowers (J:=J) «D» q) M.imagCoeff y
    M.width=h*b p ∧ M.weight=weight p ∧ M.frequency=ξ p ∧
      M.damping=materialHessianPart H Complex.imCLM p ∧ M.chirp=materialHessianPart H Complex.reCLM p ∧
      (U a:ℂ)+Complex.I*(V a:ℂ)=∑ i,(h:ℂ)^grade i*((h*b p:ℝ):ℂ)^shift i*
        frozenRead q «D» (fun x => P i a (p,x)) (z p) y (h*b p) := by
  intro M U V
  have atP {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : Z → B) : T.extend f p=f p :=
    (T.extend_germ f hp).self_of_nhds
  refine ⟨congrArg (fun t => h*t) (atP b),atP weight,atP ξ,
    atP (materialHessianPart H Complex.imCLM),atP (materialHessianPart H Complex.reCLM),?_⟩
  let E := NativeFrozenSlot J n «D» q
  let c (u : E) := nativeTaylorCoefficient q «D» P z p u a
  let d := h*b p
  let scale (u : E) := d^frozenGrade shift u*∏ l,(y l)^frozenPower u l
  let «π» : Y₀ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : A₀ => ℝ) a
  have channel (im : Bool) :
      «π» (M.polynomial frozenCoordinate (nativeSlotGrade (n:=n) «D» q shift) (nativeSlotPowers (J:=J) «D» q)
        (if im then M.imagCoeff else M.realCoeff) y) =
      ∑ u : E,scale u*h^grade u.1.1*channelRead im (c u) := by
    unfold PolynomialMark.polynomial
    rw [map_sum,← (Fintype.equivFin (NativeFrozenSlot J n «D» q)).sum_comp]
    apply Finset.sum_congr rfl
    intro u _
    have off : ¬ (false = true) := by decide
    have selectReal : (if false then M.imagCoeff else M.realCoeff) = M.realCoeff := if_neg off
    cases im
    · rw [selectReal]
      simp only [M,globalNativeTaylorMark,nativeSlotGrade,nativeSlotPowers,Equiv.symm_apply_apply,atP,
        map_smul,smul_eq_mul,channelRead,scale,frozenCoordinate,«π»,c,d,mul_assoc] <;> rfl
    · simp only [M,globalNativeTaylorMark,nativeSlotGrade,nativeSlotPowers,Equiv.symm_apply_apply,atP,
        map_smul,smul_eq_mul,ite_true,channelRead,scale,frozenCoordinate,«π»,c,d,mul_assoc] <;> rfl
  change ((«π» U:ℝ):ℂ)+Complex.I*((«π» V:ℝ):ℂ)=_
  rw [show «π» U=_ from channel false,show «π» V=_ from channel true]
  push_cast
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  have comb (u : E) : (scale u:ℂ)*(h:ℂ)^grade u.1.1*((c u).re:ℂ)+
      Complex.I*((scale u:ℂ)*(h:ℂ)^grade u.1.1*((c u).im:ℂ)) =
      (scale u:ℂ)*(h:ℂ)^grade u.1.1*c u := by
    have e : ((c u).re:ℂ)+Complex.I*((c u).im:ℂ)=c u := by apply Complex.ext <;> simp
    calc
      _ = (scale u:ℂ)*(h:ℂ)^grade u.1.1*(((c u).re:ℂ)+Complex.I*((c u).im:ℂ)) := by ring
      _ = _ := congrArg (fun z : ℂ => (scale u:ℂ)*(h:ℂ)^grade u.1.1*z) e
  refine Eq.trans (b := ∑ u : E,(scale u:ℂ)*(h:ℂ)^grade u.1.1*c u)
    (Finset.sum_congr rfl (fun u _ => comb u)) ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  unfold frozenRead
  rw [Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [eval_physical_box (n*«D»+q) _ ((frozenRow_degree «D» k.val _ _).trans (by omega)),Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  dsimp only [scale,frozenGrade,frozenPower,c,nativeTaylorCoefficient,frozenCoefficient,d]
  push_cast
  ring

end ForwardPolynomial

section CenteredAngle

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
local notation "Z₀" => P × X₀
local notation "Phase" => ℝ × X₀
local notation "Mat" => P × Phase
variable {s : ℕ} {K Ω : Set (P × E n)}

/-- Read the original center-angle key at the requested physical source
width. The positive inverse buffer is extended on the early material
plateau, independently of any angular rule. -/
def physicalMaterialKey (T : NativeMaterialBuffer K Ω) (b : Z₀ → ℝ) (p : Mat) : ℝ × Z₀ :=
  let m := (p.1,p.2.2)
  (T.ratio b (p.2.1,m),m)

theorem physicalMaterialKey_smooth (T : NativeMaterialBuffer K Ω) (b : Z₀ → ℝ) (opΩ : IsOpen Ω)
    (sb : ContDiffOn ℝ ∞ b Ω) (pos : ∀ m∈Ω,0<b m) : ContDiff ℝ ∞ (physicalMaterialKey T b) := by
  have key : ContDiff ℝ ∞ (fun p : Mat => (p.1,p.2.2)) := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  exact ((T.ratio_smooth opΩ b sb pos).comp ((contDiff_fst.comp contDiff_snd).prodMk key)).prodMk key

theorem physicalMaterialKey_read (T : NativeMaterialBuffer K Ω) (b : Z₀ → ℝ) (θ : P) (x : X₀)
    (d : ℝ) (hp : (θ,x)∈T.body) : physicalMaterialKey T b (θ,(d,x))=(d/b (θ,x),(θ,x)) := by
  change (T.ratio b (d,(θ,x)), (θ,x)) = (d / b (θ,x), (θ,x))
  rw [T.ratio_read b hp d]

def angularNativeMark (T : NativeMaterialBuffer K Ω) (b : Z₀ → ℝ)
    (A : GrowingPrimaryMenu (Fin s) (ℝ × Z₀) n) (p : Mat) : PolynomialMark (Fin s) n (criticalDim n) :=
  {A.mark (physicalMaterialKey T b p) with width := p.2.1}

theorem angularNativeMark_smooth (T : NativeMaterialBuffer K Ω) (b : Z₀ → ℝ)
    (A : GrowingPrimaryMenu (Fin s) (ℝ × Z₀) n) (opΩ : IsOpen Ω) (sb : ContDiffOn ℝ ∞ b Ω)
    (pos : ∀ p∈Ω,0<b p) : PolynomialMarkSmooth (angularNativeMark T b A) := by
  have key := physicalMaterialKey_smooth T b opΩ sb pos
  exact ⟨contDiff_fst.comp contDiff_snd,A.smoothMark.weight.comp key,A.smoothMark.frequency.comp key,
    A.smoothMark.damping.comp key,A.smoothMark.chirp.comp key,fun i => (A.smoothMark.realCoeff i).comp key,
    fun i => (A.smoothMark.imagCoeff i).comp key⟩

/-- The angle retains its original material value at every width. The two
finite coefficient arrays are shared by the angular continuation and the
spatial plan, so their mark identity is definitional. -/
def angularCenteredNativeMenu {Θ : Type*} (key : Θ → P) (T : NativeMaterialBuffer K Ω) (b : Z₀ → ℝ)
    (A : GrowingPrimaryMenu (Fin s) (ℝ × Z₀) n) (opΩ : IsOpen Ω) (sb : ContDiffOn ℝ ∞ b Ω)
    (pos : ∀ p∈Ω,0<b p) (plateau : ∀ y : X₀,‖y‖<1 → A.cutoff y=1) : CenteredGaussianMenu Θ n where
  size := s
  coordinate := A.coordinate
  grade := A.grade
  multi := A.powers
  cutoff := A.cutoff
  regularCutoff := A.smoothCutoff
  compactCutoff := A.compactCutoff
  plateau := plateau
  data θ p := angularNativeMark T b A (key θ,p)
  smooth θ := by
    have sm := angularNativeMark_smooth T b A opΩ sb pos
    let e : Phase → Mat := fun z => (key θ,z)
    have se : ContDiff ℝ ∞ e := contDiff_const.prodMk contDiff_id
    exact ⟨sm.width.comp se,sm.weight.comp se,sm.frequency.comp se,sm.damping.comp se,sm.chirp.comp se,
      fun i => (sm.realCoeff i).comp se,fun i => (sm.imagCoeff i).comp se⟩

theorem centered_native_mark {Θ : Type*} (key : Θ → P) (T : NativeMaterialBuffer K Ω) (b : Z₀ → ℝ)
    (A : GrowingPrimaryMenu (Fin s) (ℝ × Z₀) n) (opΩ : IsOpen Ω) (sb : ContDiffOn ℝ ∞ b Ω)
    (pos : ∀ p∈Ω,0<b p) (plateau : ∀ y : X₀,‖y‖<1 → A.cutoff y=1) (θ : Θ) (v : Phase) :
    (angularCenteredNativeMenu key T b A opΩ sb pos plateau).mark θ v = angularNativeMark T b A (key θ,v) := rfl

end CenteredAngle

section ActualGlobalFamily

variable {Θ M «ι» S : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [Fintype «ι»] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] {k : ℕ}
local notation "N₀" => E k
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M

/-- Both cutoff profiles belong to the same finite primary. These are
the forward amplitudes in the outer material, including the derivative
of the inner cutoff before application of the normal inverse. -/
def positiveForwardProfiles (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ) (G : X₀ → Y₀)
    (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Mat₀) (symm : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ X₀)
    (vs : List Col₀) (χ : X₀ → ℝ) (ρ : ℝ) (z : X₀) (d : Pos₀) : X₀ → Y₀ × Y₀ :=
  let AB := finitePrimaryCovectorAmplitudes H symm hp (fun _ => 1) ρ d vs
  primaryReconstructedAmplitudes j μ G frame strength ξ
    (fun y => χ (ρ • y) • AB.1 y) (fun y => χ (ρ • y) • AB.2 y) z d

/-- A single actual material with six recoverable parameters and the two
entire chart positions. Its amplitudes are read forward, without making
a width-zero assertion by dividing a rotation identity. -/
structure PositiveForwardMaterial (site : Site) (i : «ι») (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Mat₀) (symm : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ X₀)
    (vs : List Col₀) (χ η : X₀ → ℝ) (ρ : ℝ) (z : X₀) (d : Pos₀) where
  placed : FixedGaussianMaterial site
  source : placed.source=i
  center : placed.center=z
  width : placed.width=d
  frequency : placed.frequency=ξ
  cutoff : placed.cutoff=fun y => η (ρ • y)
  cosine : placed.cosine=fun y => (positiveForwardProfiles j μ G frame strength H symm hp ξ vs χ ρ z d y).1
  sine : placed.sine=fun y => (positiveForwardProfiles j μ G frame strength H symm hp ξ vs χ ρ z d y).2
  realField : placed.nativeReal=reconstructedPosition j μ G
    (fun x => χ (ρ • primaryOffset z d x) • primaryRealPart (pulledPrimary H symm hp ξ z d vs) x) frame strength
  imagField : placed.nativeImag=reconstructedPosition j μ G
    (fun x => χ (ρ • primaryOffset z d x) • primaryImagPart (pulledPrimary H symm hp ξ z d vs) x) frame strength

/-- Construct the full positive-width pair for every material angle,
center and admissible width prior to any finite choice of nodes. The
common flight radius controls the true native effective support d/ρ.
Each angle can have a distinct directed Hessian and transport column. -/
theorem exists_continuous_native_placements {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] (A : Set Z) (ca : IsCompact A) (K : Set X₀) (ck : IsCompact K)
    (Ω : Set (Z × X₀)) (opΩ : IsOpen Ω) (parameters : A ×ˢ K⊆Ω)
    (site : Site) (i : «ι») (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ α : ℝ) (hμ : μ≠0)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (O : Set X₀) (op : IsOpen O) (source : PhysicalShapeRowSource μ α G frame strength O)
    (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x)) (hf : ContDiffOn ℝ ∞ frame O)
    (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (inside : K⊆O∩CenteredGaussianMenu.sourceInterior site i)
    (H : Z × X₀ → Mat₀) (ξ : Z × X₀ → StrongDual ℝ X₀) (vs : Z × X₀ → List Col₀)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (χ η : X₀ → ℝ) (sc : ContDiff ℝ ∞ χ) (se : ContDiff ℝ ∞ η) (cc : HasCompactSupport χ)
    (ce : HasCompactSupport η) (one : ∀ y∈tsupport χ,η y=1)
    (ρ : ℝ → ℝ) (nonzero : ∀ᶠ d in 𝓝[>] (0:ℝ),ρ d≠0)
    (shrink : Tendsto (fun d => d/ρ d) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∃ cap>0,∃ V : Set X₀,IsOpen V ∧ K⊆V ∧ ∃ valid : A ×ˢ V⊆Ω,
      ∀ d : Pos₀,(d:ℝ)≤cap → ∀ (z : X₀) (hz : z ∈ V) (θ : A),
      Nonempty (PositiveForwardMaterial site i j μ G frame strength (H (θ.val,z))
        (symm _ (valid ⟨θ.property,hz⟩)) (pos _ (valid ⟨θ.property,hz⟩))
        (ξ (θ.val,z)) (vs (θ.val,z)) χ η (ρ d) z d) := by
  obtain ⟨A',V,oa,ov,cover,centers,buffer⟩ := generalized_tube_lemma ca ck opΩ parameters
  let U := (O∩CenteredGaussianMenu.sourceInterior site i)∩V
  obtain ⟨T⟩ := exists_gaussianSourceTube K (tsupport χ ∪ tsupport η) U ck (cc.union ce)
    ((op.inter isOpen_interior).inter ov) (fun _ hx => ⟨inside hx,centers hx⟩)
  obtain ⟨cap,cp,small⟩ := exists_gaussian_radius_width T.cap T.positive shrink nonzero
  have valid : A ×ˢ T.centerWindow⊆Ω := fun p hp => buffer ⟨cover hp.1,(T.inside hp.2).2⟩
  refine ⟨cap,cp,T.centerWindow,T.openCenters,T.centers,valid,?_⟩
  intro d hd z hz θ
  have h := small d ⟨d.property,hd⟩
  have guard := T.cutoff_body χ subset_union_left z hz d h.1 h.2
  have out := T.cutoff_body η subset_union_right z hz d h.1 h.2
  have mark := valid (show (θ.val,z)∈A ×ˢ T.centerWindow from ⟨θ.property,hz⟩)
  obtain ⟨B,si,center,width,freq,cut,re,im,real,imag⟩ := exists_finitePrimary_reconstructed_material
    site i j μ α hμ G frame strength O op source imm hf ht normal (H (θ.val,z)) (symm _ mark) (pos _ mark)
    (ξ (θ.val,z)) (vs (θ.val,z)) χ η sc se ce one (ρ d) h.1 z d
    (fun _ hx => (guard hx).1.1) (fun _ hx => (interior_subset (out hx).1.2).1)
    (by rintro _ ⟨x,hx,rfl⟩; exact (interior_subset (out hx).1.2).2)
  exact ⟨⟨B,si,center,width,freq,cut,re,im,real,imag⟩⟩

namespace PositiveForwardMaterial

variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {μ : ℝ} {G : (E n) → (E (criticalDim n))}
  {frame : (E n) → (E k) →L[ℝ] (E (criticalDim n))} {strength : (E n) → (E k) →L[ℝ] (E k)}
  {H : Matrix (Fin n) (Fin n) ℂ} {symm : H.transpose=H} {hp : (phaseImaginaryWeight H).PosDef} {ξ : StrongDual ℝ (E n)}
  {vs : List (Fin n → MvPolynomial (Fin n) ℂ)} {χ η : (E n) → ℝ} {ρ : ℝ} {z : (E n)} {d : {d : ℝ // 0<d}}
  (B : PositiveForwardMaterial site i j μ G frame strength H symm hp ξ vs χ η ρ z d)

/-- The locally uncut observer sees the original Riesz positions on a
whole observation germ. Thus their derivatives at a positive width can
be used directly in the Hermitian receiver estimate. -/
theorem inner_germs (x : X₀) (h : ‖ρ • primaryOffset z d x‖<1)
    (one : ∀ y : X₀,‖y‖<1 → χ y=1) :
    let f := pulledPrimary H symm hp ξ z d vs
    (B.placed.nativeReal =ᶠ[𝓝 x] reconstructedPosition j μ G (primaryRealPart f) frame strength) ∧
    (B.placed.nativeImag =ᶠ[𝓝 x] reconstructedPosition j μ G (primaryImagPart f) frame strength) := by
  intro f
  let O := {y : X₀ | ‖ρ • primaryOffset z d y‖<1}
  have op : IsOpen O := isOpen_lt (by unfold primaryOffset; fun_prop) continuous_const
  have agree (v : X₀ → X₀) : EqOn (fun y => χ (ρ • primaryOffset z d y) • v y) v O :=
    fun y hy => by
      change χ (ρ • primaryOffset z d y) • v y = v y
      rw [one _ hy,one_smul]
  rw [B.realField,B.imagField]
  exact ⟨(reconstructedPosition_eqOn j μ G _ _ frame strength op (agree _)).eventuallyEq_of_mem (op.mem_nhds h),
    (reconstructedPosition_eqOn j μ G _ _ frame strength op (agree _)).eventuallyEq_of_mem (op.mem_nhds h)⟩

/-- The actual physical Hermitian Gram on the inner patch. The equality
uses both derivatives of the positively placed forward pair, and
therefore applies to every native direction pair including repeated slots. -/
theorem inner_hermitian (x u v : X₀) (h : ‖ρ • primaryOffset z d x‖<1)
    (one : ∀ y : X₀,‖y‖<1 → χ y=1) :
    let f := pulledPrimary H symm hp ξ z d vs
    let R := reconstructedPosition j μ G (primaryRealPart f) frame strength
    let I := reconstructedPosition j μ G (primaryImagPart f) frame strength
    (1/2:ℝ)*(inner ℝ (fderiv ℝ B.placed.nativeReal x u) (fderiv ℝ B.placed.nativeReal x v)+
      inner ℝ (fderiv ℝ B.placed.nativeImag x u) (fderiv ℝ B.placed.nativeImag x v)) =
      (1/2:ℝ)*(inner ℝ (fderiv ℝ R x u) (fderiv ℝ R x v)+inner ℝ (fderiv ℝ I x u) (fderiv ℝ I x v)) := by
  intro f R I
  obtain ⟨re,im⟩ := B.inner_germs x h one
  rw [re.fderiv_eq,im.fderiv_eq]

end PositiveForwardMaterial
end ActualGlobalFamily

section OriginalAngularRealization
open scoped NNReal ENNReal

variable {P Θ M «ι» : Type*} {S : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype «ι»]
local notation "Z₀" => P × X₀
local notation "Par" => P × (ℝ × X₀)
local notation "Phase" => ℝ × X₀
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
variable {k s : ℕ} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ} {F : M → (E (criticalDim n))}
  {«D» : NormalMeanChart S k F (site.chart i) σ} {cover : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Θ}
  {K Ω : Set (P × E n)} {C W : Set (E n)} {ρ : ℝ → ℝ}

/-- For the Taylor mother the realization consumes the given change of
density on the original law. Its polynomial-mark identity is constructed;
measurability of the original resolved covector follows by evaluating
the jointly smooth finite coefficient table. The original Jacobian,
signed intensity and transport are retained. -/
def angularNativeRealization (key : Θ → P) (ckey : Continuous key)
    (T : NativeMaterialBuffer K Ω) (b : Z₀ → ℝ) (A : GrowingPrimaryMenu (Fin s) (ℝ × Z₀) n)
    (opΩ : IsOpen Ω) (sb : ContDiffOn ℝ ∞ b Ω) (bp : ∀ p∈Ω,0<b p)
    (plateau : ∀ y : X₀,‖y‖<1 → A.cutoff y=1)
    (plan : GaussianSourcePlan (angularCenteredNativeMenu key T b A opΩ sb bp plateau) site i C W ρ)
    (data : GaussianSourceMeasure cover) (pol : GaussianSourcePlan.EnergyAgreement plan data)
    (order : ℕ) (vanish : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 0)) (t : MeanIntensityField cover)
    (ν : Measure Θ) (w : X₀ → Θ → ℝ≥0) (cw : ∀ z,Continuous (w z))
    (density : Par → ℝ) (body : Set Phase)
    (placed : ∀ z∈body,z.2∈plan.tube.centerWindow)
    (law : ∀ z∈body,(plan.materialFromEnergy data pol order vanish).siteLaw z.2=
      ν.withDensity (fun θ => (w z.2 θ:ENNReal)))
    (scalar : ∀ z∈body,∀ θ,density (key θ,z)=
      (((plan.materialFromEnergy data pol order vanish).siteIntensity t z.2)*data.jacobian z.2)*(w z.2 θ:ℝ)) :
    GaussianSourcePlan.AngularMaterialRealization plan data pol order vanish t ν key
      (angularNativeMark T b A) density body where
  angle _ := id
  weight := w
  measurableWeight z _ := (cw z.2).aemeasurable
  measurableAngle _ _ := measurable_id.aemeasurable
  originalLaw z hz := by rw [Measure.map_id]; exact law z hz
  center := placed
  mark x := ae_of_all _ fun θ d _ => (centered_native_mark key T b A opΩ sb bp plateau θ (d,x)).symm
  factor x := ae_of_all _ fun θ d hz => scalar (d,x) hz θ
  measurableSlot z hz y := by
    let raw := angularNativeMark T b A
    let g := angularCenteredNativeMenu key T b A opΩ sb bp plateau
    let R := data.transport.symm.toContinuousLinearMap.comp «D».ofNativeSlots
    let value := fun p : P => R (fun a : Fin n × Fin n => (raw (p,z)).cutSlot g.cutoff g.coordinate
      g.grade g.multi 0 y (nativeSlotBasis n a.1) (nativeSlotBasis n a.2))
    have sm := angularNativeMark_smooth T b A opΩ sb bp
    have smooth : ContDiff ℝ ∞ value := by
      apply R.contDiff.comp
      apply contDiff_pi.mpr
      intro a
      exact (PolynomialMark.cutSlot_joint raw sm g.cutoff g.regularCutoff g.coordinate g.grade g.multi
        (fun _ => 0) contDiff_const (nativeSlotBasis n a.1) (nativeSlotBasis n a.2)).comp
        ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
    have eq : (fun θ => (plan.materialFromEnergy data pol order vanish).resolved z.2 y θ z.1)=
        fun θ => value (key θ) := by
      funext θ
      change (if z.2∈plan.tube.centerWindow then _ else _)=_
      rw [if_pos (placed z hz)] <;> rfl
    rw [eq]
    exact (smooth.continuous.comp ckey).aestronglyMeasurable

end OriginalAngularRealization

section RecursionMenu

variable {Z S τ κ ν : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [Fintype τ] [Fintype κ] [Fintype ν] [DecidableEq ν] {k : ℕ}
local notation "N₀" => E k
local notation:max "Terms" vs:arg => Fin (List.length vs) × Fin 3

/-- The purchased real and imaginary menu is produced from ordinary
native data on a common fixed section, with every derivative in the
original Riesz receiver. Its finite slot count follows from the early
transport order and the chosen observer Taylor order. -/
theorem exists_native_transport_material_family (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (K Ω : Set Z) (O V : Set X₀) (ck : IsCompact K) (insideK : K⊆Ω)
    (opΩ : IsOpen Ω) (opO : IsOpen O) (opV : IsOpen V)
    (phys : PhysicalShapeRowSource μ α G frame strength O)
    (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x)) (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (z : Z → X₀)
    (car con : Z → X₀ → Matrix κ I₀ ℂ) (dir : Z → I₀ → X₀ → Matrix κ I₀ ℂ)
    (probe : Matrix ν κ ℂ) (cols : Matrix I₀ ν ℂ) (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → I₀ → ℂ)
    (b weight : Z → ℝ) (order q : ℕ) (χ : X₀ → ℝ) (regχ : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (sH : ∀ a c,ContDiffOn ℝ ∞ (fun p => H p a c) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (sz : ContDiffOn ℝ ∞ z Ω) (symm : ∀ p∈Ω,(H p).transpose=H p)
    (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (centered : MapsTo (fun p => nativeForwardPoint (H p) (z p)) Ω V)
    (original : ∀ p∈Ω,∀ y∈V,nativeBackPoint (H p) y∈O)
    (sc : ∀ a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => car p.1 p.2 a i) (Ω ×ˢ O))
    (sg : ∀ a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => con p.1 p.2 a i) (Ω ×ˢ O))
    (sd : ∀ i a l,ContDiffOn ℝ ∞ (fun p : Z × X₀ => dir p.1 i p.2 a l) (Ω ×ˢ O))
    (sL : ∀ a i,ContDiffOn ℝ ∞ (fun p => L p a i) Ω) (sB : ∀ i,ContDiffOn ℝ ∞ (fun p => B p i) Ω)
    (sb : ContDiffOn ℝ ∞ b Ω) (sw : ContDiffOn ℝ ∞ weight Ω)
    (pivot : ∀ p∈Ω,(probe*(Complex.I • car p (z p))*cols).det≠0)
    (gram : ∀ p∈Ω,(twoColumnGram (nativeProjectedColumn (H p) (z p) (dir p) (L p) (B p))).PosDef)
    (reserve : ∀ p∈Ω,∀ a≤3*order+n,∀ c≤3*order+n,
      let U := nativeProjectedColumn (H p) (z p) (dir p) (L p) (B p)
      ((a:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+
        ((c:ℝ)+1)*spectralMinus (gramCross U) (gramDet U)≠0) :
    let Q := fun p => nativeWhitenedOperator (H p) (z p) (car p) (con p) (dir p) (b p:ℂ)
    let R := fun p => pivotComplement probe cols (Complex.I • car p (z p))
    let U := fun p => nativeProjectedColumn (H p) (z p) (dir p) (L p) (B p)
    let fs := materialCoefficients Q R L B 1 U (fun p => (b p:ℂ)) order
    let «D» := n*(3*order+1)
    let P := fun (u : Terms fs) (a : A₀) =>
      markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) (3*order) a u.2
    let grade := fun u : Terms fs => positiveGrade fs u.1
    ∃ T : NativeMaterialBuffer K Ω,
      ∃ A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot (Terms fs) n «D» q))) (ℝ × Z) n,
        A.mark=globalNativeTaylorMark q «D» T P z grade b weight ξ H ∧
        A.parameters=Icc (0:ℝ) 1 ×ˢ K ∧ A.cutoff=χ ∧ A.coordinate=frozenCoordinate ∧
        A.grade=nativeSlotGrade (n:=n) «D» q (fun u : Terms fs => u.2.val) ∧ A.powers=nativeSlotPowers (J:=Terms fs) «D» q ∧
        ∀ p∈Ω,∀ hs : (H p).transpose=H p,∀ hp : (phaseImaginaryWeight (H p)).PosDef,
          let W := physicalCoframe (H p) hs hp
          let Op := stressOperators 1 (whitenedHessian (H p)) (W (z p))
            (sourceCoordinates W (car p)) (sourceCoordinates W (con p)) (directionCoordinates W (nativeRoot (H p)) (dir p))
          fs.map (fun f => f p) = normalizeHistory (b p:ℂ)
            (transportCoefficients Op (Complex.I • car p (z p)) (L p) (B p) 1 (U p) order (R p)) := by
  intro Q R U fs «D» P grade
  have sf := native_whitened_material_smooth Ω opΩ O V opV order H z car con dir probe cols L B (fun p => (b p:ℂ))
    sH sz symm pos centered original sc sg sd sL sB (Complex.ofRealCLM.contDiff.comp_contDiffOn sb)
    pivot gram reserve
  have sr (u : Terms fs) (a : A₀) : SmoothCoefficientsOn (Ω ×ˢ O) (P u a) :=
    markedReceiverRow_regular basis j μ α G frame strength H ξ _ (3*order) Ω O opO phys imm hf ht normal
      sH symm pos sξ (sf order le_rfl _ (fs.get_mem u.1)) a u.2
  have fits : MapsTo z Ω O := by
    intro p hp
    have actual := original p hp _ (centered hp)
    rwa [nativeBackPoint_forward _ (symm p hp) (pos p hp)] at actual
  obtain ⟨T,A,r,menu,cut,coordEq,g,e⟩ := exists_globalNativeTaylorMenu q «D» K Ω O ck insideK opΩ opO P sr z sz
    fits grade (fun u : Terms fs => u.2.val) b weight ξ H sb sw sξ sH (fun p hp => symm p (insideK hp))
    (fun p hp => pos p (insideK hp)) χ regχ cc
  refine ⟨T,A,r,menu,cut,coordEq,g,e,?_⟩
  intro p _ hs hp
  exact native_whitened_same_physical_list H z car con dir R L B _ order p hs hp

end RecursionMenu

section JointAmplitudeRemainder

variable {Z J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [Fintype J]

/-- One price for the complete continuum of center-angle marks. Only
partial derivatives in the observer direction enter the Taylor
polynomial. Their supremum is taken jointly in material and observer
on the early compact product, including when either set is empty. -/
theorem exists_joint_frozenRead_price (q «D» : ℕ) (P : J → Z × X₀ → Pol₀)
    (K Ω : Set Z) (L O : Set X₀) (ck : IsCompact K) (cl : IsCompact L)
    (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K⊆Ω) (lo : L⊆O)
    (smooth : ∀ u,SmoothCoefficientsOn (Ω ×ˢ O) (P u))
    (degree : ∀ u,∀ p∈K,∀ x∈L,(P u (p,x)).totalDegree≤«D») :
    ∃ A≥0,∀ p∈K,∀ u z Y,∀ d : ℝ,0≤d →
      (∀ t∈Icc (0:ℝ) 1,z+t • (d • Y)∈L) →
      ‖eval (fun l => (Y l:ℂ)) (P u (p,z+d • Y))-frozenRead q «D» (fun x => P u (p,x)) z Y d‖ ≤
        A*d^(q+1)*(1+‖Y‖)^(n*«D»+q+1) := by
  let read (v : J × (I₀ → Fin («D»+1))) (w : Z × X₀) := (P v.1 w).coeff (boundedMomentExponent «D» v.2)
  let jet (v : J × (I₀ → Fin («D»+1))) (w : Z × X₀) := iteratedFDeriv ℝ (q+1) (fun x => read v (w.1,x)) w.2
  have reg (v) : ContDiffOn ℝ ∞ (jet v) (Ω ×ˢ O) :=
    spatial_slice_jet_smoothOn (read v) _ (opΩ.prod op) (smooth v.1 _) (q+1)
  obtain ⟨C,nn,paid⟩ := exists_compact_coefficient_jet_price (fun _ : J × (I₀ → Fin («D»+1)) => K ×ˢ L)
    (fun _ => ck.prod cl) jet
    (fun v p hp => (reg v).contDiffAt ((opΩ.prod op).mem_nhds ⟨ko hp.1,lo hp.2⟩)) 0 0
  let count := (Fintype.card (I₀ → Fin («D»+1)):ℝ)
  refine ⟨count*(C/(q.factorial:ℝ)),by dsimp [count]; positivity,?_⟩
  intro p hp i z Y d hd track
  have hit : z+d • Y∈L := by simpa only [one_smul] using track 1 ⟨zero_le_one,le_rfl⟩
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
      ‖read (i,b) (p,z+d • Y)-frechetTaylor (fun x => read (i,b) (p,x)) q z (d • Y)‖≤
        (C/(q.factorial:ℝ))*d^(q+1)*A^(q+1) := by
    have sl : ContDiffOn ℝ ∞ (fun x => read (i,b) (p,x)) O :=
      (smooth i _).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ko hp,hx⟩)
    have bound (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖jet (i,b) (p,z+t • (d • Y))‖≤C := by
      simpa only [Nat.add_zero,norm_iteratedFDeriv_zero] using
        paid (i,b) 0 le_rfl (p,z+t • (d • Y)) ⟨hp,track t ht⟩
    have e := norm_sub_frechetTaylor_le_of_contDiffAt (n:=q) z (d • Y) C
      (fun t ht => (sl.contDiffAt (op.mem_nhds (lo (track t ht)))).of_le (by simp)) bound
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd,mul_pow] at e
    have y : ‖Y‖^(q+1)≤A^(q+1) := pow_le_pow_left₀ (norm_nonneg _) (by dsimp [A]; linarith) _
    exact e.trans (by
      calc
        _ = (C/(q.factorial:ℝ))*d^(q+1)*‖Y‖^(q+1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left y (by positivity))
  rw [eval_physical_box «D» _ (degree i p hp _ hit),frozenRead_eq_taylor,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _b : I₀ → Fin («D»+1), A^(n*«D»)*((C/(q.factorial:ℝ))*d^(q+1)*A^(q+1)) := by
      apply Finset.sum_le_sum
      intro b _
      rw [mul_comm ((P i (p,z+d • Y)).coeff _),← mul_sub,norm_mul]
      exact mul_le_mul (growth b) (tail b) (norm_nonneg _) (pow_nonneg (zero_le_one.trans big) _)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count,A,Nat.add_assoc,pow_add,pow_one]
      ring

/-- Real and imaginary finite mark coefficients are read in the same
forward channel as the elected untruncated polynomial. -/
def complexMarkReading {s : ℕ} (M : PolynomialMark (Fin s) n (criticalDim n))
    (grade : Fin s → ℕ) (powers : Fin s → I₀ → ℕ) (Y : X₀) (a : A₀) : ℂ :=
  ((M.polynomial frozenCoordinate grade powers M.realCoeff Y a:ℝ):ℂ)+
  Complex.I*((M.polynomial frozenCoordinate grade powers M.imagCoeff Y a:ℝ):ℂ)

/-- The original positive-width dephased receiver differs from this
particular finite mark by the Taylor tail, uniformly in all original
angles. Neither the position nor the mark is replaced after pricing. -/
theorem exists_mark_reading_remainder (q «D» : ℕ) (P : J → A₀ → Z × X₀ → Pol₀)
    (K Ω : Set Z) (L O : Set X₀) (ck : IsCompact K) (cl : IsCompact L)
    (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K⊆Ω) (lo : L⊆O) (T : NativeMaterialBuffer K Ω)
    (smooth : ∀ u a,SmoothCoefficientsOn (Ω ×ˢ O) (P u a)) (degree : ∀ u a,∀ p∈K,∀ x∈L,(P u a (p,x)).totalDegree≤«D»)
    (z : Z → X₀) (grade shift : J → ℕ) (b weight : Z → ℝ) (ξ : Z → StrongDual ℝ X₀) (H : Z → Mat₀) :
    ∃ A≥0,∀ p∈K,∀ h∈Icc (0:ℝ) 1,∀ Y : X₀,∀ a : A₀,
      let d := h*b p
      let M := globalNativeTaylorMark q «D» T P z grade b weight ξ H (h,p)
      d∈Icc (0:ℝ) 1 → (∀ t∈Icc (0:ℝ) 1,z p+t • (d • Y)∈L) →
      ‖(∑ u,(h:ℂ)^grade u*(d:ℂ)^shift u*
          eval (fun l => (Y l:ℂ)) (P u a (p,z p+d • Y)))-
        complexMarkReading M (nativeSlotGrade (n:=n) «D» q shift) (nativeSlotPowers (J:=J) «D» q) Y a‖ ≤
        A*d^(q+1)*(1+‖Y‖)^(n*«D»+q+1) := by
  obtain ⟨C,hC,paid⟩ := exists_joint_frozenRead_price q «D» (fun v : J × A₀ => P v.1 v.2) K Ω L O
    ck cl opΩ op ko lo (fun v => smooth v.1 v.2) (fun v => degree v.1 v.2)
  refine ⟨(Fintype.card J:ℝ)*C,by positivity,?_⟩
  intro p hp h hh Y a d M hd track
  have f := (nativeTaylorMark_forward q «D» T P z grade shift b weight ξ H p (T.includes hp) h Y a).2.2.2.2.2
  change ‖(∑ u, _)-complexMarkReading M _ _ Y a‖≤_
  rw [show complexMarkReading M _ _ Y a=_ from f,← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _u : J,C*d^(q+1)*(1+‖Y‖)^(n*«D»+q+1) := by
      apply Finset.sum_le_sum
      intro u _
      rw [← mul_sub,norm_mul]
      have small : ‖(h:ℂ)^grade u*(d:ℂ)^shift u‖≤1 := by
        rw [norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg hh.1,abs_of_nonneg hd.1]
        exact mul_le_one₀ (pow_le_one₀ hh.1 hh.2) (pow_nonneg hd.1 _) (pow_le_one₀ hd.1 hd.2)
      exact (mul_le_of_le_one_left (norm_nonneg _) small).trans (paid p hp (u,a) (z p) Y d hd.1 track)
    _ = _ := by simp [mul_assoc]

end JointAmplitudeRemainder

section PlacedComparison

variable {Z S τ M «ι» : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype «ι»] {k : ℕ}
local notation "N₀" => E k
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation:max "Terms" fs:arg => Fin (List.length fs) × Fin 3
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ

/-- Positive-width comparison of both entire native positions on their
common inner region with the two quadratures of the elected Taylor
mark. The original carrier modulus, the physical d² and all its
observer powers remain visible. -/
theorem exists_placed_forward_mark_price (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (K Ω : Set Z) (L O : Set X₀) (ck : IsCompact K) (cl : IsCompact L)
    (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K⊆Ω) (lo : L⊆O) (T : NativeMaterialBuffer K Ω)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (z : Z → X₀) (b weight : Z → ℝ)
    (fs : List (Z → Col₀)) (q «D» : ℕ) (sf : ∀ f∈fs,SmoothColumnOn Ω f)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef) :
    let rows := fun (u : Terms fs) a => markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) «D» a u.2
    let grade := fun u : Terms fs => positiveGrade fs u.1
    let shift := fun u : Terms fs => u.2.val
    let cap := n*(«D»+1)
    let mark := globalNativeTaylorMark q cap T rows z grade b weight ξ H
    ∃ C≥0,∀ (p : Z) (hp : p ∈ K),∀ (h : ℝ) (hh : 0<h), h≤1 → ∀ hb : 0<b p, b p≤1 → ∀ Y : X₀,
      let d := h*b p
      let w : Pos₀ := ⟨d,mul_pos hh hb⟩
      let x := z p+d • Y
      (∀ t∈Icc (0:ℝ) 1,z p+t • (d • Y)∈L) →
      ∀ vs : List Col₀,fs.map (fun f => f p)=normalizeHistory (b p:ℂ) vs →
        (∀ u : Fin vs.length,∀ a,(vs.get u a).totalDegree≤«D») →
        ∀ (site : Site) (i : «ι») (χ η : X₀ → ℝ) (ρ : ℝ),‖ρ • Y‖<1 →
          (∀ y : X₀,‖y‖<1 → χ y=1) →
          ∀ B : PositiveForwardMaterial site i j μ G frame strength (H p) (symm p (ko hp))
            (pos p (ko hp)) (ξ p) vs χ η ρ (z p) w,∀ a : A₀,
          let c := primaryCarrier (H p) (ξ p) (z p) d x
          let model := complexMarkReading (mark (h,p)) (nativeSlotGrade (n:=n) cap q shift)
            (nativeSlotPowers (J:=Terms fs) cap q) Y a
          ‖((B.placed.nativeReal x a:ℝ):ℂ)+Complex.I*((B.placed.nativeImag x a:ℝ):ℂ)-
            (d:ℂ)^2*c*model‖ ≤
            d^2*Real.exp (-primaryDamping (H p) Y)*(C*d^(q+1)*(1+‖Y‖)^(n*cap+q+1)) := by
  intro rows grade shift cap mark
  have regular (u : Terms fs) (a : A₀) : SmoothCoefficientsOn (Ω ×ˢ O) (rows u a) :=
    markedReceiverRow_regular basis j μ α G frame strength H ξ _ «D» Ω O op phys imm hf ht normal
      sH symm pos sξ (sf _ (fs.get_mem u.1)) a u.2
  obtain ⟨C,nn,paid⟩ := exists_mark_reading_remainder q cap rows K Ω L O ck cl opΩ op ko lo T regular
    (fun _ _ _ _ _ _ => rebasePolynomial_degree ..) z grade shift b weight ξ H
  refine ⟨C,nn,?_⟩
  intro p hp h hh h1 hb b1 Y d w x track vs same deg site i χ η ρ interiorRead one B a c model
  have hd : 0<d := mul_pos hh hb
  have d1 : d≤1 := mul_le_one₀ h1 hb.le b1
  have offset : primaryOffset (z p) d x=Y := by
    simp [primaryOffset,x,smul_smul,hd.ne']
  have ratio : d/b p=h := by dsimp [d]; field_simp [hb.ne']
  let A := receiverAmplitude grade shift d h (fun u a y => rows u a (p,y))
  have physical := material_column_physical_read basis j μ G frame strength H ξ fs vs p
    (symm p (ko hp)) (pos p (ko hp)) «D» (b p) d hb hd (z p) same deg
  dsimp only at physical
  rw [ratio] at physical
  obtain ⟨r,t⟩ := B.inner_germs x (by
    change ‖ρ • primaryOffset (z p) d x‖ < 1
    rw [offset]
    exact interiorRead) one
  let value := (d:ℂ)^2*c*A a (x,Y)
  have re : B.placed.nativeReal x a=value.re := by
    rw [r.self_of_nhds]
    simpa only [covectorChannel_false,receiverCochannel,channelRead,Complex.reCLM_apply,offset]
      using physical false a x
  have im : B.placed.nativeImag x a=value.im := by
    rw [t.self_of_nhds]
    simpa only [covectorChannel_true,receiverCochannel,channelRead,Complex.imCLM_apply,offset]
      using physical true a x
  have read : ((value.re:ℝ):ℂ)+Complex.I*((value.im:ℝ):ℂ)=value := by apply Complex.ext <;> simp
  have tail : ‖A a (x,Y)-model‖≤C*d^(q+1)*(1+‖Y‖)^(n*cap+q+1) := paid p hp h ⟨hh.le,h1⟩ Y a ⟨hd.le,d1⟩ track
  rw [re,im,read]
  change ‖(d:ℂ)^2*c*A a (x,Y)-(d:ℂ)^2*c*model‖≤_
  rw [← mul_sub,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd.le]
  have modulus : ‖c‖=Real.exp (-primaryDamping (H p) Y) := by
    simpa only [c,offset] using primaryCarrier_norm (H p) (ξ p) (z p) d x
  rw [modulus]
  exact mul_le_mul_of_nonneg_left tail (by positivity)

/-- Transfer the jointly purchased Hermitian Taylor estimate to the
actual two global positions. The first equality identifies the exact
charged tensor slot of those positions. The following inequalities
control every ambient material-observation jet of that same scalar
representative, on the original moving path. -/
theorem exists_placed_hermitian_taylor (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    (m q «D» : ℕ) (K Ω : Set Z) (L O : Set X₀) (ck : IsCompact K) (cl : IsCompact L)
    (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K⊆Ω) (lo : L⊆O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sb : ContDiffOn ℝ ∞ b Ω) (sw : ContDiffOn ℝ ∞ weight Ω) (sf : ∀ f∈fs,SmoothColumnOn Ω f) (a l : I₀) :
    let E := ratioReceiverEnergy basis j μ G frame strength H ξ fs b weight «D» a l
    ∃ c>0,∃ C≥0,∀ (p : Z) (hp : p ∈ K),∀ z Y : X₀,∀ (h : ℝ) (hh : 0<h), h≤1 → ∀ hb : 0<b p,b p≤1 →
      let d := h*b p
      let w : Pos₀ := ⟨d,mul_pos hh hb⟩
      let x := z+d • Y
      (∀ t∈Icc (0:ℝ) 1,z+t • (d • Y)∈L) →
      ∀ vs : List Col₀,fs.map (fun f => f p)=normalizeHistory (b p:ℂ) vs →
        (∀ u : Fin vs.length,∀ t,(vs.get u t).totalDegree≤«D») →
        ∀ (site : Site) (i : «ι») (χ η : X₀ → ℝ) (ρ : ℝ),‖ρ • Y‖<1 →
          (∀ y : X₀,‖y‖<1 → χ y=1) →
          ∀ B : PositiveForwardMaterial site i j μ G frame strength (H p) (symm p (ko hp))
            (pos p (ko hp)) (ξ p) vs χ η ρ z w,
          E (((h,p),x),Y)=weight p*((1/2:ℝ)*(
            inner ℝ (fderiv ℝ B.placed.nativeReal x (e₀ a)) (fderiv ℝ B.placed.nativeReal x (e₀ l))+
            inner ℝ (fderiv ℝ B.placed.nativeImag x (e₀ a)) (fderiv ℝ B.placed.nativeImag x (e₀ l)))) ∧
          ∀ k≤m,‖iteratedFDeriv ℝ k E (((h,p),x),Y)-
            frechetTaylor (iteratedFDeriv ℝ k E) q ((((0,p),z):(ℝ × Z) × X₀),Y)
              (h • (((1,0),b p • Y),0))‖≤C*h^(q+1)*Real.exp (-c*‖Y‖^2) := by
  intro E
  obtain ⟨c,hc,C,hC,paid⟩ := exists_marked_receiver_taylor basis j μ α G frame strength H ξ fs b weight
    m q «D» Ω O opΩ op K L ck cl ko lo phys imm hf ht normal sH sξ symm pos sb sw sf a l
  refine ⟨c,hc,C,hC,?_⟩
  intro p hp z Y h hh h1 hb b1 d w x track vs same deg site i χ η ρ interiorRead one B
  have hd : 0<d := mul_pos hh hb
  have offset : primaryOffset z d x=Y := by simp [primaryOffset,x,smul_smul,hd.ne']
  have hx : x∈O := lo (by simpa only [x,one_smul] using track 1 ⟨zero_le_one,le_rfl⟩)
  have physical := same_material_receiver_hermitian basis j μ α G frame strength H ξ fs b weight «D» Ω O opΩ op
    phys imm hf ht normal sH sξ symm pos sb sf p (ko hp) z x hx h hh hb vs same deg a l
  dsimp only at physical
  change E (((h,p),x),primaryOffset z d x)=_ at physical
  rw [offset] at physical
  have e := B.inner_hermitian x (e₀ a) (e₀ l) (by
    change ‖ρ • primaryOffset z d x‖ < 1
    rw [offset]
    exact interiorRead) one
  refine ⟨physical.trans (congrArg (fun t : ℝ => weight p*t) e.symm),?_⟩
  exact paid p hp z Y h ⟨hh.le,h1⟩ ⟨hb.le,b1⟩ track


/-- Average before selecting angles, at one actual physical width d.
The normalized scale d/b can vary across the original finite law. Its
denominator gets a positive minimum on the original compact family.
The bound for the upper integral also records the signed material's
full mass through its actual underlying angular measure. -/
theorem exists_original_angle_receiver_remainder (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    (m q «D» : ℕ) (K Ω : Set Z) (L O : Set X₀) (ck : IsCompact K) (cl : IsCompact L)
    (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K⊆Ω) (lo : L⊆O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sb : ContDiffOn ℝ ∞ b Ω) (sw : ContDiffOn ℝ ∞ weight Ω) (sf : ∀ f∈fs,SmoothColumnOn Ω f)
    (width : ∀ p∈K,b p∈Ioc (0:ℝ) 1) (a l : I₀) :
    let E := ratioReceiverEnergy basis j μ G frame strength H ξ fs b weight «D» a l
    ∃ r>0,∃ c>0,∃ C≥0,∀ (Θ : Type*) [MeasurableSpace Θ] (law : Measure Θ) [IsFiniteMeasure law]
      (key : Θ → Z), (∀ᵐ θ ∂law,key θ∈K) → ∀ z Y : X₀,∀ d∈Icc (0:ℝ) r,
      (∀ t∈Icc (0:ℝ) 1,z+t • (d • Y)∈L) → ∀ k≤m,
      let err := fun θ =>
        let p := key θ
        let h := d/b p
        iteratedFDeriv ℝ k E (((h,p),z+d • Y),Y)-
          frechetTaylor (iteratedFDeriv ℝ k E) q ((((0,p),z):(ℝ × Z) × X₀),Y)
            (h • (((1,0),b p • Y),0))
      let fee := C*(d/r)^(q+1)*Real.exp (-c*‖Y‖^2)
      (∫⁻ θ, ENNReal.ofReal ‖err θ‖ ∂law) ≤ ENNReal.ofReal fee*law univ ∧
      ‖∫ θ,err θ ∂law‖≤fee*law.real univ ∧
      (AEStronglyMeasurable err law → Integrable err law) := by
  intro E
  obtain ⟨r,hr,small⟩ := ck.exists_forall_le' (sb.continuousOn.mono ko) (a:=0) (fun p hp => (width p hp).1)
  obtain ⟨c,hc,C,hC,paid⟩ := exists_marked_receiver_taylor basis j μ α G frame strength H ξ fs b weight
    m q «D» Ω O opΩ op K L ck cl ko lo phys imm hf ht normal sH sξ symm pos sb sw sf a l
  refine ⟨r,hr,c,hc,C,hC,?_⟩
  intro Θ _ law _ key support z Y d hd track k hk err fee
  have bound : ∀ᵐ θ ∂law,‖err θ‖≤fee := by
    filter_upwards [support] with θ hp
    let p := key θ
    have bp : 0<b p := (width _ hp).1
    have floor : r≤b p := small _ hp
    have quot : d/b p∈Icc (0:ℝ) 1 :=
      ⟨div_nonneg hd.1 bp.le,(div_le_one bp).2 (hd.2.trans floor)⟩
    have eq : (d/b p)*b p=d := div_mul_cancel₀ d bp.ne'
    have row := paid p hp z Y (d/b p) quot ⟨bp.le,(width _ hp).2⟩
      (fun t ht => by simpa only [eq] using track t ht) k hk
    rw [eq] at row
    have ratio : d/b p≤d/r := div_le_div_of_nonneg_left hd.1 hr floor
    exact row.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ quot.1 ratio _) hC) (Real.exp_pos _).le)
  refine ⟨?_,norm_integral_le_of_norm_le_const bound,fun hm => (integrable_const fee).mono' hm bound⟩
  calc
    _ ≤ ∫⁻ _ : Θ, ENNReal.ofReal fee ∂law := lintegral_mono_ae (bound.mono (fun _ h => ENNReal.ofReal_le_ofReal h))
    _ = _ := lintegral_const _

end PlacedComparison
end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
