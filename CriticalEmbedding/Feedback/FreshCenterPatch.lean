import CriticalEmbedding.Feedback.FreshCenterGraph

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology MatrixOrder ComplexOrder
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n m : ℕ}
local notation "X₀" => CriticalEmbedding.E n
local notation "Pos₀" => {v : ℝ // 0 < v}

section Native
open Module (Basis)
open MvPolynomial
open GlobalEmbedding.Paper GlobalEmbedding.Offline CriticalEmbedding.NewBatch06
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.SignedPencils.P04
variable {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)
local notation "I₀" => Fin n
local notation "A₀" => Fin (criticalDim n)
local notation "Mat₀" => Matrix I₀ I₀ ℂ
local notation "Pol₀" => MvPolynomial I₀ ℂ
local notation "Col₀" => Fin n → Pol₀
local notation "N₀" => CriticalEmbedding.E k
local notation:max "Terms" fs:arg => Fin (List.length fs) × Fin 3
local notation "P₀" => (ℝ × Z) × X₀

local notation "J₀" => P₀ × X₀
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ



set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000

local notation "w₁" => (⟨1,one_pos⟩ : Pos₀)

/-- Local smoothness on the genuine marked patch.  The aperture and
all observer velocities belong to the same installed pair. -/
theorem fresh_center_patch (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (w : Pos₀) (weight : Z → ℝ)
    («D» : ℕ) (Ω : Set Z) (O : Set X₀) (opΩ : IsOpen Ω) (op : IsOpen O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (positive : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sw : ContDiffOn ℝ ∞ weight Ω)
    (sf : ∀ f∈fs,SmoothColumnOn Ω f) (i l : I₀) :
    let U : Set P₀ := (univ ×ˢ Ω) ×ˢ O
    let V := U ×ˢ (univ : Set X₀)
    let F := freshActualAmplitude basis j μ G frame strength H ξ fs «D» w
    (∀ a, ContDiffOn ℝ ∞ (F a) V) ∧
    ContDiffOn ℝ ∞ (freshReceiverNumerator basis j μ G frame strength H ξ fs
       (fun _ => (w:ℝ)) weight «D» i l) V ∧
    ContDiffOn ℝ ∞ (freshReceiverExponent H) V := by
  intro U V F
  have ov : IsOpen V := ((isOpen_univ.prod opΩ).prod op).prod isOpen_univ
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

  let width := fun v => time v*(w:ℝ)
  have wt : ContDiffOn ℝ ∞ width U := time.contDiff.contDiffOn.mul contDiffOn_const
  have amp (a : A₀) : ContDiffOn ℝ ∞ (F a) V :=
    mixedAmplitude_smoothOn (n*(«D»+1)) U grade shift width time rows wt
      time.contDiff.contDiffOn rs (fun _ _ _ _ => rebasePolynomial_degree ..) a
  let speed := fun a (d : I₀) (q : J₀) =>
    mixedSlowVelocity receiverLift (fun t => H (mark t)) (fun t => ξ (mark t)) width (F a) q d
  have fst {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : P₀ → Y}
      (h : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fun q : J₀ => f q.1) V :=
    h.comp contDiffOn_fst (fun _ h => h.1)
  have Y (d : I₀) : ContDiffOn ℝ ∞ (fun q : J₀ => (q.2 d:ℂ)) V :=
    (Complex.ofRealCLM.comp ((PiLp.proj 2 (fun _ : I₀ => ℝ) d).comp
      (ContinuousLinearMap.snd ℝ P₀ X₀))).contDiff.contDiffOn
  have dh (d r : I₀) : ContDiffOn ℝ ∞ (fun q:J₀ => H (mark q.1) d r) V :=
    fst (mp (sH d r))
  have vel (a : A₀) (d : I₀) : ContDiffOn ℝ ∞ (speed a d) V := by
    have df := (amp a).fderiv_of_isOpen ov (m:=∞) (by simp)
    have lin : ContDiffOn ℝ ∞ (fun q:J₀ => ∑ r, H (mark q.1) d r * (q.2 r:ℂ)) V :=
      ContDiffOn.sum (s:=Finset.univ) fun r _ => (dh d r).mul (Y r)
    have key := Complex.ofRealCLM.contDiff.comp_contDiffOn ((fst (mp sξ)).clm_apply (contDiffOn_const (c:=e₀ d)))
    have scale := Complex.ofRealCLM.contDiff.comp_contDiffOn (fst wt)
    simp only [speed,mixedSlowVelocity,linearPhaseRow,map_sum,map_mul,eval_X,eval_C]
    exact ((contDiffOn_const.mul (key.add (scale.mul lin))).mul (amp a) |>.add
      ((scale.pow 2).mul (df.clm_apply contDiffOn_const))).add (scale.mul (df.clm_apply contDiffOn_const))
  refine ⟨amp,?_,?_⟩
  · apply (fst (mp sw)).mul
    apply contDiffOn_const.mul
    exact ContDiffOn.sum (s:=Finset.univ) fun a _ =>
      ((Complex.reCLM.contDiff.comp_contDiffOn (vel a i)).mul
        (Complex.reCLM.contDiff.comp_contDiffOn (vel a l))).add
      ((Complex.imCLM.contDiff.comp_contDiffOn (vel a i)).mul
        (Complex.imCLM.contDiff.comp_contDiffOn (vel a l)))
  · have field : ContDiffOn ℝ ∞ (fun q : J₀ =>
        (∑ i, ∑ j, H (mark q.1) i j * (q.2 i:ℂ) * (q.2 j:ℂ)).im) V :=
      Complex.imCLM.contDiff.comp_contDiffOn (ContDiffOn.sum (s:=Finset.univ) fun i _ =>
        ContDiffOn.sum (s:=Finset.univ) fun j _ => ((dh i j).mul (Y i)).mul (Y j))
    have eq : freshReceiverExponent H = fun q : J₀ =>
        -((∑ i, ∑ j, H (mark q.1) i j * (q.2 i:ℂ) * (q.2 j:ℂ)).im) := by
      funext q
      change -(2*primaryDamping (H q.1.1.2) q.2) =
        -((∑ i, ∑ j,H q.1.1.2 i j * (q.2 i:ℂ) * (q.2 j:ℂ)).im)
      simp only [primaryDamping,primaryHessian_apply]
      ring
    rw [eq]
    exact field.neg

def freshCenterReadPrice (m n terms cap : ℕ) (A B M R c : ℝ) : ℝ :=
  let K := (2:ℝ)^m
  let f := freshAmplitudeBill (m+1) n cap
    (fun u:Fin terms × Fin 3 => terms-1-u.1.val) (fun u => u.2.val) R
  let N := n*K*A
  freshGaussianCost m (2*(cap*n+1))
    (freshNumeratorPrice n m f (K*(B+K*N)) M) (max 1 ((n:ℝ)*K*N)) c

/-- All-rate closure for the original positive-width energy at one
measured point. The bill is determined by the four prepaid finite
tables, independently of the shift clock and the integration offset. -/
theorem fresh_center_raw (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (w : Pos₀) (weight : Z → ℝ)
    («D» : ℕ) (Ω : Set Z) (O : Set X₀) (opΩ : IsOpen Ω) (op : IsOpen O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (positive : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sw : ContDiffOn ℝ ∞ weight Ω)
    (sf : ∀ f∈fs,SmoothColumnOn Ω f) (i l : I₀)
    (x : X₀) (p v : Z) (h : ℝ) (Y : X₀) (time : ‖h‖ ≤ 1) (small : (w:ℝ) ≤ 1)
    (A B M R c : ℝ) (an : 0 ≤ A) (bn : 0 ≤ B) (mn : 0 ≤ M)
    (rn : 0 ≤ R) (cp : 0 < c) :
    let E := ratioReceiverEnergy basis j μ G frame strength H ξ fs (fun _ => (w:ℝ)) weight «D» i l
    let cap := n*(«D»+1)
    let q : J₀ := (((h,v),0),Y)
    let φ := freshCenterShift w x p
    let T := fun (a:A₀) (u:Terms fs) (z:J₀) =>
      markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) «D» a u.2
        ((φ z).1.1.2,(φ z).1.2)
    ∀ U : Set J₀, IsOpen U → q ∈ U → MapsTo φ U (((univ ×ˢ Ω) ×ˢ O) ×ˢ univ) →
      (∀ i j, JetBudget m w₁ U {q} (fun z => H (φ z).1.1.2 i j) A) →
      (∀ i, JetBudget m w₁ U {q} (fun z => (ξ (φ z).1.1.2 (e₀ i):ℂ)) B) →
      JetBudget m w₁ U {q} (fun z => weight (φ z).1.1.2) M →
      (∀ a (u:Terms fs) (b : I₀ → Fin (cap+1)), JetBudget (m+1) w₁ U {q} (fun z =>
        ((w:ℝ):ℂ)^u.2.val * (T a u z).coeff (boundedMomentExponent cap b)) R) →
      c*‖Y‖^2 ≤ 2*primaryDamping (H (p+(w:ℝ) • v)) Y →
      ∀ k ≤ m, ‖iteratedFDeriv ℝ k (freshCenterZoom E w x p) q‖ ≤
        freshCenterReadPrice m n fs.length cap A B M R c * Real.exp (-(c/2)*‖Y‖^2) := by
  intro E cap q φ T U ou hit maps mat xi rate row gap
  let K := (2:ℝ)^m
  let N := (n:ℝ)*K*A
  let f := freshAmplitudeBill (m+1) n cap
    (fun u:Terms fs => positiveGrade fs u.1) (fun u => u.2.val) R
  have fn : 0 ≤ f := by
    unfold f freshAmplitudeBill
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  have nn : 0 ≤ K*(B+K*N) := by unfold N K; positivity
  have gg : 0 ≤ freshNumeratorPrice n m f (K*(B+K*N)) M := by
    have slow : 0 ≤ freshSlowPrice m f (K*(B+K*N)) := by unfold freshSlowPrice; positivity
    unfold freshNumeratorPrice
    positivity
  obtain ⟨regular,sa,sq⟩ := fresh_center_patch basis j μ α G frame strength H ξ fs w weight
    «D» Ω O opΩ op phys imm hf ht normal sH sξ symm positive sw sf i l
  have sm : ContDiff ℝ ∞ φ := by unfold φ freshCenterShift; fun_prop
  have ov : IsOpen ((((univ:Set ℝ) ×ˢ Ω) ×ˢ O) ×ˢ (univ:Set X₀)) := ((isOpen_univ.prod opΩ).prod op).prod isOpen_univ
  have df (a : A₀) z (hz : z ∈ U) :=
    ((regular a).contDiffAt (ov.mem_nhds (maps hz))).differentiableAt (by simp)
  have col (a : A₀) := fresh_center_columns (m:=m) basis j μ G frame strength
    H ξ fs «D» w x p q U ou hit time a R (row a)
  obtain ⟨phase,power⟩ := fresh_center_phase w x p H ξ q U ou hit time small an bn mat xi
  have num := fresh_center_rows basis j μ G frame strength H ξ fs weight «D» i l w x p q U ou
    hit small time fn nn mn (cap*n) df col phase rate
  refine fresh_center_gaussian (m:=m) basis j μ G frame strength H ξ fs (fun _ => (w:ℝ)) weight «D» i l w x p h v Y
    (2*(cap*n+1)) gg (le_max_left 1 ((n:ℝ)*K*N)) cp U ou hit
    (sa.comp sm.contDiffOn maps) (sq.comp sm.contDiffOn maps) ?_ ?_ gap
  · intro k hk
    have readout := num.2.2 k hk q (mem_singleton q)
    simp only [one_pow,one_mul] at readout
    exact readout
  · intro k hk
    have pay := power.2.2 k hk q (mem_singleton q)
    simp only [one_pow,one_mul] at pay
    exact pay.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Incoming interface for fresh_center_turn: regularity on all material
parameters and one uniform anisotropic estimate through the required
order. Only the actual support of the density needs a coefficient bill. -/
theorem fresh_center_joint (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (w : Pos₀) (weight : Z → ℝ)
    («D» : ℕ) (Ω : Set Z) (O : Set X₀) (opΩ : IsOpen Ω) (op : IsOpen O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (positive : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sw : ContDiffOn ℝ ∞ weight Ω)
    (sf : ∀ f∈fs,SmoothColumnOn Ω f) (i l : I₀)
    (small : (w:ℝ) ≤ 1) (support : tsupport weight ⊆ Ω)
    (A B M R c : ℝ) (an : 0 ≤ A) (bn : 0 ≤ B) (mn : 0 ≤ M)
    (rn : 0 ≤ R) (cp : 0 < c) :
    let E := ratioReceiverEnergy basis j μ G frame strength H ξ fs (fun _ => (w:ℝ)) weight «D» i l
    let cap := n*(«D»+1)
    (∀ x∈O, ∀ p : Z, ∀ h ∈ Icc (0:ℝ) 1, ∀ v : Z, p + (w:ℝ) • v ∈ tsupport weight → ∀ Y : X₀,
    let q : J₀ := (((h,v),0),Y)
    let φ := freshCenterShift w x p
    let T := fun (a:A₀) (u:Terms fs) (z:J₀) =>
      markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) «D» a u.2
        ((φ z).1.1.2,(φ z).1.2)
    let U := φ ⁻¹' ((((univ : Set ℝ) ×ˢ Ω) ×ˢ O) ×ˢ (univ : Set X₀))
    (∀ i j, JetBudget m w₁ U {q} (fun z => H (φ z).1.1.2 i j) A) ∧
    (∀ i, JetBudget m w₁ U {q} (fun z => (ξ (φ z).1.1.2 (e₀ i):ℂ)) B) ∧
    JetBudget m w₁ U {q} (fun z => weight (φ z).1.1.2) M ∧
    (∀ a (u:Terms fs) (b : I₀ → Fin (cap+1)), JetBudget (m+1) w₁ U {q} (fun z =>
      ((w:ℝ):ℂ)^u.2.val * (T a u z).coeff (boundedMomentExponent cap b)) R) ∧
    c*‖Y‖^2 ≤ 2*primaryDamping (H (p+(w:ℝ) • v)) Y) →
    let fee := max 0 (freshCenterReadPrice m n fs.length cap A B M R c)
    (∀ x ∈ O, ∀ h ∈ Icc (0:ℝ) 1, ∀ p : Z, ∀ Y : X₀, ContDiffAt ℝ ∞ E (((h,p),x),Y)) ∧
    (∀ x ∈ O, ∀ p : Z, ∀ h ∈ Icc (0:ℝ) 1, ∀ v : Z, ∀ Y : X₀, ∀ k ≤ m,
        ‖iteratedFDeriv ℝ k (freshCenterZoom E w x p) (((h,v),0),Y)‖ ≤
          fee * Real.exp (-(c/2)*‖Y‖^2)) := by
  intro E cap paid fee
  let V := (((univ : Set ℝ) ×ˢ Ω) ×ˢ O) ×ˢ (univ : Set X₀)
  have ov : IsOpen V := ((isOpen_univ.prod opΩ).prod op).prod isOpen_univ
  have outside (q : J₀) (act : q.1.1.2 ∉ tsupport weight) : E =ᶠ[𝓝 q] (0:J₀ → ℝ) := by
    have off := notMem_tsupport_iff_eventuallyEq.mp act
    have local_zero : ∀ᶠ t : J₀ in 𝓝 q, weight t.1.1.2 = 0 :=
      (show ContinuousAt (fun t:J₀ => t.1.1.2) q by fun_prop).eventually off
    filter_upwards [local_zero] with t ht
    simp only [E,ratioReceiverEnergy,mixedSlowEnergy,ht,zero_mul,Pi.zero_apply]
  refine ⟨?_,?_⟩
  · intro x hx h _ p Y
    by_cases hit : p ∈ tsupport weight
    · obtain ⟨_,sa,sq⟩ := fresh_center_patch basis j μ α G frame strength H ξ fs w weight
        «D» Ω O opΩ op phys imm hf ht normal sH sξ symm positive sw sf i l
      have hv : ((((h,p),x),Y):J₀) ∈ V := ⟨⟨⟨mem_univ _,support hit⟩,hx⟩,mem_univ _⟩
      exact (sa.mul (Real.contDiff_exp.comp_contDiffOn sq)).contDiffAt (ov.mem_nhds hv)
    exact (show ContDiffAt ℝ ∞ (0:J₀ → ℝ) (((h,p),x),Y) from
      contDiffAt_const).congr_of_eventuallyEq (outside _ hit)
  · intro x hx p h hh v Y k hk
    let q : J₀ := (((h,v),0),Y)
    let φ := freshCenterShift w x p
    have smooth : Continuous φ := by unfold φ freshCenterShift; fun_prop
    by_cases hit : p + (w:ℝ) • v ∈ tsupport weight
    · have ob : (φ q).1.2 ∈ O := by simpa [φ,freshCenterShift,q] using hx
      have live : q ∈ φ ⁻¹' V := ⟨⟨⟨mem_univ _,support hit⟩,ob⟩,mem_univ _⟩
      obtain ⟨H₁,H₂,H₃,H₄,H₅⟩ := paid x hx p h hh v hit Y
      have tm : ‖h‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hh.1]; exact hh.2
      have est := fresh_center_raw (m:=m) basis j μ α G frame strength H ξ fs w weight
        «D» Ω O opΩ op phys imm hf ht normal sH sξ symm positive sw sf i l
        x p v h Y tm small A B M R c an bn mn rn cp (φ ⁻¹' V)
        (ov.preimage smooth) live (fun _ hz => hz) H₁ H₂ H₃ H₄ H₅ k hk
      exact est.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    have dead : freshCenterZoom E w x p =ᶠ[𝓝 q] (0 : J₀ → ℝ) :=
      (outside (φ q) hit).comp_tendsto (smooth.tendsto q)
    change ‖iteratedFDeriv ℝ k (freshCenterZoom E w x p) q‖ ≤ _
    rw [(dead.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg (le_max_left _ _) (Real.exp_pos _).le

end Native
#print axioms fresh_center_patch
#print axioms fresh_center_raw
#print axioms fresh_center_joint
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
