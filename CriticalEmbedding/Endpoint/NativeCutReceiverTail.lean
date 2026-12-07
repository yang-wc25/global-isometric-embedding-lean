import CriticalEmbedding.Endpoint.NativePrimaryMaterialFamily
import CriticalEmbedding.Endpoint.WhitenedPrimaryCutoff

/-!
# The Hermitian tail of a primary cut before normal reconstruction

The moving cutoff has its own independent parameter ρ. The wavelength
is d², and the normalized transport parameter is h=d/b. The position
contains the actual Riesz image of the differentiated cutoff. In the
dephased position that term has physical coefficient dρ. Neither the
cutoff center nor the shape inverse is moved to a sampling node.
-/
noncomputable section
open Set Filter Metric MeasureTheory Matrix MvPolynomial Manifold Bundle
open GlobalEmbedding.Offline GlobalEmbedding.Paper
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
local notation "A₀" => Fin (criticalDim n)
local notation "I₀" => Fin n
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ
local notation "Mat₀" => Matrix I₀ I₀ ℂ
local notation "Pol₀" => MvPolynomial I₀ ℂ
local notation "Col₀" => Fin n → Pol₀
local notation "Pos₀" => {d : ℝ // 0<d}
local notation "coord₀" l => PiLp.proj 2 (fun _ : I₀ => ℝ) l

section Correction

variable {S τ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
  {k : ℕ}
local notation "N₀" => E k

/-- Riesz reading of one basis entry of sym(dχ⊗c). The expression uses
the physical divided row at the observer, with its original strengths. -/
def cutNormalEntry (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (x : X₀) (a : A₀) (l i : I₀) : ℝ :=
  integerFeedbackStressRead j (cutoffSymmetricProduct (coord₀ l) (e₀ i))
    (nativeAmbientRows basis j μ G frame strength x a)

theorem cutNormalEntry_smooth (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ α : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (O : Set X₀) (op : IsOpen O) (phys : PhysicalShapeRowSource μ α G frame strength O)
    (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x)) (hf : ContDiffOn ℝ ∞ frame O)
    (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (a : A₀) (l i : I₀) :
    ContDiffOn ℝ ∞ (fun x => cutNormalEntry basis j μ G frame strength x a l i) O :=
  (integerFeedbackStressRead j (cutoffSymmetricProduct (coord₀ l) (e₀ i))).contDiff.comp_contDiffOn
    ((nativeAmbientRows_smooth basis j μ α G frame strength O op phys imm hf ht normal).1 a)

theorem receiver_covector_coordinates (λ₀ : StrongDual ℝ X₀) :
    λ₀=∑ l : I₀, λ₀ (e₀ l) • (coord₀ l) := by
  ext v
  calc
    λ₀ v=λ₀ (∑ l,v l • e₀ l) := congrArg λ₀ (e₀.sum_repr v).symm
    _ = _ := by simp [map_sum,map_smul,mul_comm,Finset.sum_apply]

/-- This equality is signed and linear in the two independent slots.
In particular no operator-norm estimate is used to identify a strain. -/
theorem cutNormalEntry_read (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (χ : X₀ → ℝ) (f : X₀ → I₀ → ℂ) (im : Bool) (x : X₀) (a : A₀) :
    cutoffNormalCorrection j μ G χ (covectorChannel im f) frame strength x a =
      ∑ l,∑ i,fderiv ℝ χ x (e₀ l)*channelRead im (f x i)*cutNormalEntry basis j μ G frame strength x a l i := by
  let N := normalSynthesisMap j μ G frame strength x
  let q := nativeAmbientRows basis j μ G frame strength x a
  have eq := ambientStressRow_read basis N a (cutoffStress j χ (covectorChannel im f) x)
  rw [← normalSynthesisMap_cutoff,← eq]
  change integerFeedbackStressRead j
    (cutoffSymmetricProduct (fderiv ℝ χ x) (∑ i,channelRead im (f x i) • e₀ i)) q=_
  nth_rw 1 [receiver_covector_coordinates (fderiv ℝ χ x)]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum,cutNormalEntry,q]
  apply Finset.sum_congr rfl
  intro l _
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Differentiate the actual observation cutoff at the physical coordinate.
The derivative ρ/d is restored as dρ after the d⁴ covector and the d²
reconstructed position have been accounted for. -/
theorem observationCut_first (χ : X₀ → ℝ) (sc : ContDiff ℝ ∞ χ)
    (z x : X₀) (d ρ : ℝ) (l : I₀) :
    fderiv ℝ (observationCut χ z d ρ) x (e₀ l)=
      (ρ/d)*fderiv ℝ χ (ρ • primaryOffset z d x) (e₀ l) := by
  let J := (ρ/d) • ContinuousLinearMap.id ℝ X₀
  have guard : HasFDerivAt (fun v => ρ • primaryOffset z d v) J x := by
    simpa [primaryOffset,J,div_eq_mul_inv,smul_smul] using
      (((hasFDerivAt_id x).sub_const z).const_smul d⁻¹).const_smul ρ
  have eq := ((sc.differentiable (by simp) _).hasFDerivAt.comp x guard).fderiv
  change fderiv ℝ (χ ∘ (fun v => ρ • primaryOffset z d v)) x (e₀ l)=_
  rw [eq]
  simp [J]

end Correction

section CutAmplitude

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "Terms" fs => Fin (List.length fs) × Fin 3
local notation "P₀" => (ℝ × Z) × X₀
local notation "Aug" => ℝ × P₀
local notation "Full" => Aug × X₀

/-- The physical covector polynomial in the original Y coordinates.
The normalized column is re-read at the very same real positive root. -/
def cutCovectorRow (D : ℕ) (H : Z → Mat₀) (f : Z → Col₀) (i : I₀) (p : Z) : Pol₀ :=
  rebasePolynomial D (normalizedPhysicalMatrix (H p)) (f p i)

theorem cutCovectorRow_smooth (D : ℕ) (H : Z → Mat₀) (f : Z → Col₀) (Ω : Set Z)
    (sH : ∀ i l,ContDiffOn ℝ ∞ (fun p => H p i l) Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sf : SmoothColumnOn Ω f) (i : I₀) : SmoothCoefficientsOn Ω (cutCovectorRow D H f i) := by
  have root := (nativeRoot_material_entries H Ω sH symm pos).1
  exact rebasePolynomial_smooth Ω D _ _ (fun l b => contDiffOn_const.mul (root l b)) (sf i)

def cutCovectorPolynomial (D : ℕ) (H : Z → Mat₀) (fs : List (Z → Col₀))
    (p : Z) (h : ℝ) (Y : X₀) (i : I₀) : ℂ :=
  ∑ u : Fin fs.length,(h:ℂ)^positiveGrade fs u*
    eval (fun t => (Y t:ℂ)) (cutCovectorRow D H (fs.get u) i p)

theorem cutCovectorPolynomial_read (D : ℕ) (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀)
    (fs : List (Z → Col₀)) (p : Z) (symm : (H p).transpose=H p)
    (pos : (phaseImaginaryWeight (H p)).PosDef) (vs : List Col₀)
    (z x : X₀) (b d : ℝ) (hb : 0<b) (same : fs.map (fun f => f p)=normalizeHistory (b:ℂ) vs)
    (degree : ∀ u : Fin vs.length,∀ i,(vs.get u i).totalDegree≤D) (i : I₀) :
    pulledPrimary (H p) symm pos (ξ p) z d vs x i =
      (d:ℂ)^4*primaryCarrier (H p) (ξ p) z d x*
        cutCovectorPolynomial D H fs p (d/b) (primaryOffset z d x) i := by
  rw [pulledPrimary_scalar]
  apply congrArg (fun t => (d:ℂ)^4*primaryCarrier (H p) (ξ p) z d x*t)
  have len : fs.length=vs.length := by
    simpa only [List.length_map,normalizeHistory_length] using congrArg List.length same
  let e := finCongr len
  rw [waveValue_fin,cutCovectorPolynomial,← e.sum_comp]
  apply Finset.sum_congr rfl
  intro u _
  have slot : (fs.get u) p=(b:ℂ)^positiveGrade fs u • vs.get (e u) := by
    have a : (fs.map (fun f => f p)).get ⟨u.val,by simpa using u.isLt⟩=
        (normalizeHistory (b:ℂ) vs).get ⟨(e u).val,by simpa using (e u).isLt⟩ := by
      simp only [same,e,Fin.val_cast]
    simpa only [positiveGrade,len,e,Fin.val_cast,List.get_eq_getElem,List.getElem_map] using
      a.trans (normalizeHistory_get (b:ℂ) vs (e u))
  have cap := eval_rebased_original_offset D (H p) symm pos z x d (vs.get (e u) i) (degree (e u) i)
  have grade : positiveGrade vs (e u)=positiveGrade fs u := by simp [positiveGrade,len,e]
  simp only [cutCovectorRow,slot,Pi.smul_apply,rebasePolynomial_scale,map_smul,smul_eq_mul,grade,cap]
  change (d:ℂ)^_*_ = ((d/b:ℝ):ℂ)^_*((b:ℂ)^_*_)
  push_cast
  rw [div_pow]
  field_simp [hb.ne']

/-- Independent ρ, ratio, original material, observer and offset slots.
The last sum is the differentiated cutoff acting on the original
covector, passed through the real physical Riesz reconstruction. -/
def nativeCutSlow {S τ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ} (basis : Basis τ ℝ S)
    (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ) (G : X₀ → Y₀)
    (frame : X₀ → E k →L[ℝ] Y₀) (strength : X₀ → E k →L[ℝ] E k)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b : Z → ℝ)
    (D : ℕ) (χ : X₀ → ℝ) (a : A₀) (t : Full) : ℂ :=
  let ρ := t.1.1
  let h := t.1.2.1.1
  let p := t.1.2.1.2
  let x := t.1.2.2
  let Y := t.2
  let d := h*b p
  let rows := fun (u : Terms fs) a y => markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) D a u.2 (p,y)
  let F := receiverAmplitude (fun u : Terms fs => positiveGrade fs u.1) (fun u => u.2.val) d h rows
  (χ (ρ • Y):ℂ)*F a (x,Y) + (d:ℂ)*(ρ:ℂ)*
    ∑ l,∑ i,(fderiv ℝ χ (ρ • Y) (e₀ l):ℂ)*
      (cutNormalEntry basis j μ G frame strength x a l i:ℂ)*cutCovectorPolynomial D H fs p h Y i

def cutReceiverLift : X₀ →L[ℝ] Aug := (ContinuousLinearMap.inr ℝ ℝ P₀).comp (receiverLift (Z:=Z))

def nativeCutEnergy {S τ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ} (basis : Basis τ ℝ S)
    (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ) (G : X₀ → Y₀)
    (frame : X₀ → E k →L[ℝ] Y₀) (strength : X₀ → E k →L[ℝ] E k)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    (D : ℕ) (χ : X₀ → ℝ) (i l : I₀) : Full → ℝ :=
  mixedSlowEnergy cutReceiverLift (fun p => H p.2.1.2) (fun p => ξ p.2.1.2)
    (fun p => p.2.1.1*b p.2.1.2) (fun p => weight p.2.1.2)
    (nativeCutSlow basis j μ G frame strength H ξ fs b D χ) i l

end CutAmplitude

section PositiveRead

variable {Z S τ M ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype ι] {k : ℕ}
local notation "N₀" => E k
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) ι n M
local notation "P₀" => (ℝ × Z) × X₀
local notation "Aug" => ℝ × P₀
local notation "Full" => Aug × X₀
local notation "Terms" fs => Fin (List.length fs) × Fin 3

private theorem channel_real_times (im : Bool) (r : ℝ) (u : ℂ) :
    channelRead im ((r:ℂ)*u)=r*channelRead im u := by
  rw [← Complex.real_smul,map_smul,smul_eq_mul]

/-- The positive-width two positions have the displayed slow amplitude
on the whole chart, including both boundaries of the annulus. -/
theorem positive_forward_cut_read (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b : Z → ℝ) (D : ℕ)
    (p : Z) (symm : (H p).transpose=H p) (pos : (phaseImaginaryWeight (H p)).PosDef)
    (hb : 0<b p) (h : ℝ) (hh : 0<h) (vs : List Col₀)
    (same : fs.map (fun f => f p)=normalizeHistory (b p:ℂ) vs) (degree : ∀ u : Fin vs.length,∀ i,(vs.get u i).totalDegree≤D)
    (site : Site) (s : ι) (χ η : X₀ → ℝ) (sc : ContDiff ℝ ∞ χ) (ρ : ℝ) (z : X₀)
    (B : PositiveForwardMaterial site s j μ G frame strength (H p) symm pos (ξ p) vs χ η ρ z ⟨h*b p,mul_pos hh hb⟩)
    (im : Bool) (a : A₀) (x : X₀) :
    let d := h*b p
    let F := fun t : X₀ × X₀ => nativeCutSlow basis j μ G frame strength H ξ fs b D χ a ((ρ,((h,p),t.1)),t.2)
    (if im then B.placed.nativeImag else B.placed.nativeReal) x a=
      channelRead im (receiverCochannel (H p) (ξ p) z d F x) := by
  intro d F
  let θ := observationCut χ z d ρ
  let f := pulledPrimary (H p) symm pos (ξ p) z d vs
  let Y := primaryOffset z d x
  let c := primaryCarrier (H p) (ξ p) z d x
  let rows := fun (u : Terms fs) a y => markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) D a u.2 (p,y)
  let uncut := receiverAmplitude (fun u : Terms fs => positiveGrade fs u.1) (fun u => u.2.val) d h rows a (x,Y)
  let amp := cutCovectorPolynomial D H fs p h Y
  have hd : 0<d := mul_pos hh hb
  have ratio : d/b p=h := by dsimp [d]; field_simp [hb.ne']
  have field : (if im then B.placed.nativeImag else B.placed.nativeReal)=
      reconstructedPosition j μ G (fun y => θ y • covectorChannel im f y) frame strength := by
    cases im
    · exact B.realField
    · exact B.imagField
  have hf := (covectorChannel_smooth im f (pulledPrimary_smooth (H p) symm pos (ξ p) z d vs)).differentiable (by simp) x
  have cut := congrArg (fun t : Y₀ => t a) (reconstructedPosition_cutoff j μ G θ
    (covectorChannel im f) frame strength ((observationCut_smooth χ sc z d ρ).differentiable (by simp) x) hf)
  have raw := material_column_physical_read basis j μ G frame strength H ξ fs vs p symm pos D (b p) d hb hd z same degree im a x
  rw [ratio] at raw
  change reconstructedPosition j μ G (covectorChannel im f) frame strength x a=channelRead im ((d:ℂ)^2*c*uncut) at raw
  have comp (i) : f x i=(d:ℂ)^4*c*amp i := by
    simpa only [ratio] using cutCovectorPolynomial_read D H ξ fs p symm pos vs z x (b p) d hb same degree i
  rw [field,cut]
  change θ x*reconstructedPosition j μ G (covectorChannel im f) frame strength x a+
    cutoffNormalCorrection j μ G θ (covectorChannel im f) frame strength x a=_
  rw [raw,cutNormalEntry_read]
  simp_rw [comp]
  let A (l i : I₀) := fderiv ℝ χ (ρ • Y) (e₀ l)*cutNormalEntry basis j μ G frame strength x a l i
  have bterm (l i : I₀) :
      fderiv ℝ θ x (e₀ l)*channelRead im ((d:ℂ)^4*c*amp i)*cutNormalEntry basis j μ G frame strength x a l i=
        channelRead im (((ρ/d)*A l i:ℝ) • ((d:ℂ)^4*c*amp i)) := by
    rw [map_smul,smul_eq_mul,observationCut_first χ sc]
    dsimp only [A,Y]
    ring
  simp_rw [bterm]
  rw [← channel_real_times]
  simp_rw [← map_sum]
  rw [← map_add]
  apply congrArg (channelRead im)
  change (θ x:ℂ)*((d:ℂ)^2*c*uncut)+_= (d:ℂ)^2*c*((θ x:ℂ)*uncut+(d:ℂ)*(ρ:ℂ)*_)
  rw [mul_add]
  congr 1
  · ring
  rw [← mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.real_smul,A,Complex.ofReal_mul,Complex.ofReal_div]
  field_simp [hd.ne']
  <;> ring

end PositiveRead

section Tempered

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
local notation "Pair" => P × X₀

private theorem d_growth {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : A → V} (h : Function.HasTemperateGrowth f) :
    Function.HasTemperateGrowth (fderiv ℝ f) := by
  refine ⟨h.1.fderiv_right (by simp),?_⟩
  intro j
  obtain ⟨r,C,b⟩ := h.2 (j+1)
  exact ⟨r,C,fun x => (norm_iteratedFDeriv_fderiv (𝕜:=ℝ)).trans_le (b x)⟩

private theorem apply_growth {A U V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : A → U →L[ℝ] V} {u : A → U} (hf : Function.HasTemperateGrowth f) (hu : Function.HasTemperateGrowth u) :
    Function.HasTemperateGrowth (fun t => f t (u t)) :=
  (ContinuousLinearMap.apply ℝ V).flip.bilinear_hasTemperateGrowth hf hu

/-- A localized representative agrees on a product neighborhood for
every Y. Differentiation at the original material therefore keeps the
ρ, center, receiver and offset derivatives. -/
private theorem local_growth {K O : Set P} (T : NativeMaterialBuffer K O) (op : IsOpen O)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : P → V) (sf : ContDiffOn ℝ ∞ f O) :
    Function.HasTemperateGrowth (fun t : Pair => T.extend f t.1) :=
  ((T.compact.smul_right (f':=f)).hasTemperateGrowth (T.extend_smooth op f sf)).comp
    (ContinuousLinearMap.fst ℝ P X₀).hasTemperateGrowth

private theorem local_germ {K O : Set P} (T : NativeMaterialBuffer K O)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : P → V) {p : P} (hp : p∈K) (y : X₀) :
    (fun t : Pair => T.extend f t.1)=ᶠ[𝓝 (p,y)] fun t => f t.1 :=
  (T.extend_germ f (T.includes hp)).comp_tendsto continuous_fst.continuousAt

/-- A joint slow amplitude is passed through the true differentiated
phase and the two Hermitian velocity slots. This also covers the first
and second derivatives of the inner cutoff in the complete velocity. -/
theorem cut_energy_tempered_model (K O : Set P) (op : IsOpen O) (T : NativeMaterialBuffer K O)
    (H : P → Mat₀) (ξ : P → StrongDual ℝ X₀) (width weight : P → ℝ)
    (sH : ∀ i l,ContDiffOn ℝ ∞ (fun p => H p i l) O) (sξ : ContDiffOn ℝ ∞ ξ O)
    (sd : ContDiffOn ℝ ∞ width O) (sw : ContDiffOn ℝ ∞ weight O)
    (lift : X₀ →L[ℝ] P) (i l : I₀) (F G : A₀ → Pair → ℂ)
    (sg : ∀ a,Function.HasTemperateGrowth (G a)) (same : ∀ p∈K,∀ Y a,G a=ᶠ[𝓝 (p,Y)] F a) :
    let E := mixedSlowEnergy lift H ξ width weight F i l
    ∃ A Q : Pair → ℝ, Function.HasTemperateGrowth A ∧ Function.HasTemperateGrowth Q ∧
      (∀ p∈K,∀ Y,Q (p,Y)=2*primaryDamping (H p) Y) ∧
      ∀ p∈K,∀ Y,E=ᶠ[𝓝 (p,Y)] fun t => A t*Real.exp (-Q t) := by
  intro E
  let y (a : I₀) := Complex.ofRealCLM.comp ((coord₀ a).comp (ContinuousLinearMap.snd ℝ P X₀))
  let mat (a b : I₀) (t : Pair) := T.extend (fun p => H p a b) t.1
  let d (t : Pair) := (T.extend width t.1:ℂ)
  let face (a : I₀) (t : Pair) := (T.extend ξ t.1 (e₀ a):ℂ)
  let v (a : A₀) (i : I₀) (t : Pair) := Complex.I*(face i t+d t*∑ b,mat i b t*y b t)*G a t+
    d t^2*fderiv ℝ (G a) t (lift (e₀ i),0)+d t*fderiv ℝ (G a) t (0,e₀ i)
  have hm (a b) := local_growth (n:=n) T op _ (sH a b)
  have hd := Complex.ofRealCLM.hasTemperateGrowth.comp (local_growth (n:=n) T op _ sd)
  have hv (a i) : Function.HasTemperateGrowth (v a i) := by
    have hf := Complex.ofRealCLM.hasTemperateGrowth.comp
      (apply_growth (local_growth (n:=n) T op ξ sξ) (Function.HasTemperateGrowth.const (e₀ i)))
    have hs := Function.HasTemperateGrowth.sum (s:=Finset.univ) (fun b _ => (hm i b).mul (y b).hasTemperateGrowth)
    have dv (u : Pair) := apply_growth (d_growth (sg a)) (Function.HasTemperateGrowth.const u)
    exact (((((Function.HasTemperateGrowth.const Complex.I).mul (hf.add (hd.mul hs))).mul (sg a)).add
      ((hd.pow 2).mul (dv _))).add (hd.mul (dv _)))
  let A := fun t : Pair => T.extend weight t.1*((1/2:ℝ)*∑ a,(v a i t).re*(v a l t).re+(v a i t).im*(v a l t).im)
  let Q := fun t : Pair => (∑ a,∑ b,mat a b t*y a t*y b t).im
  have ga : Function.HasTemperateGrowth A := (local_growth T op _ sw).mul ((Function.HasTemperateGrowth.const _).mul
    (Function.HasTemperateGrowth.sum fun a _ => ((Complex.reCLM.hasTemperateGrowth.comp (hv a i)).mul
      (Complex.reCLM.hasTemperateGrowth.comp (hv a l))).add
      ((Complex.imCLM.hasTemperateGrowth.comp (hv a i)).mul (Complex.imCLM.hasTemperateGrowth.comp (hv a l)))))
  have gq : Function.HasTemperateGrowth Q := Complex.imCLM.hasTemperateGrowth.comp
    (Function.HasTemperateGrowth.sum fun a _ => Function.HasTemperateGrowth.sum fun b _ =>
      ((hm a b).mul (y a).hasTemperateGrowth).mul (y b).hasTemperateGrowth)
  have quad {p : P} (hp : p∈K) (Y : X₀) : Q=ᶠ[𝓝 (p,Y)] fun t => 2*primaryDamping (H t.1) t.2 := by
    filter_upwards [continuous_fst.continuousAt.eventually (T.openBody.mem_nhds (T.includes hp))] with t ht
    simp only [Q,mat,NativeMaterialBuffer.extend,T.plateau ht,one_smul,primaryDamping,primaryHessian_apply]
    dsimp [y]
    ring
  refine ⟨A,Q,ga,gq,fun p hp Y => (quad hp Y).self_of_nhds,?_⟩
  intro p hp Y
  have eqv (a i) : v a i=ᶠ[𝓝 (p,Y)] fun t => mixedSlowVelocity lift H ξ width (F a) t i := by
    filter_upwards [same p hp Y a,(same p hp Y a).fderiv,continuous_fst.continuousAt.eventually
      (T.openBody.mem_nhds (T.includes hp))] with t atValue atDerivative ht
    simp [v,mixedSlowVelocity,linearPhaseRow,face,mat,d,y,NativeMaterialBuffer.extend,T.plateau ht,atValue,atDerivative]
  filter_upwards [quad hp Y,local_germ T weight hp Y,Filter.eventually_all.mpr (fun a => eqv a i),
    Filter.eventually_all.mpr (fun a => eqv a l)] with t hQ hw first second
  simp only [E,mixedSlowEnergy,A,hQ,hw,first,second]

end Tempered

section MaterialWindow

variable {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
local notation "N₀" => E k
local notation "P₀" => (ℝ × Z) × X₀
local notation "Aug" => ℝ × P₀
local notation "Full" => Aug × X₀
local notation "Terms" fs => Fin (List.length fs) × Fin 3

def cutMaterialBox (K : Set Z) (L : Set X₀) : Set Aug :=
  Icc (0:ℝ) 1 ×ˢ ((Icc (0:ℝ) 1 ×ˢ K) ×ˢ L)

def cutMaterialOpen (Ω : Set Z) (O : Set X₀) : Set Aug :=
  univ ×ˢ ((univ ×ˢ Ω) ×ˢ O)

private def cutMaterialParam : Aug →L[ℝ] Z :=
  ((ContinuousLinearMap.snd ℝ ℝ Z).comp (ContinuousLinearMap.fst ℝ (ℝ × Z) X₀)).comp
    (ContinuousLinearMap.snd ℝ ℝ P₀)

private def cutMaterialObs : Aug →L[ℝ] X₀ :=
  (ContinuousLinearMap.snd ℝ (ℝ × Z) X₀).comp (ContinuousLinearMap.snd ℝ ℝ P₀)

private def cutRatio : Aug →L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ Z).comp (ContinuousLinearMap.fst ℝ (ℝ × Z) X₀)).comp
    (ContinuousLinearMap.snd ℝ ℝ P₀)

/-- Build the tempered germ of the complete amplitude out of the finite
coordinate boxes of the normalized transport. Only the compact material
and the physical observer are extended. The offset remains unrestricted.
The width ratio and the cutoff scale are independent smooth variables. -/
theorem nativeCutSlow_tempered (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (K Ω : Set Z) (L O : Set X₀) (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K⊆Ω) (lo : L⊆O)
    (T : NativeMaterialBuffer (cutMaterialBox K L) (cutMaterialOpen Ω O))
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b : Z → ℝ) (D : ℕ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sf : ∀ f∈fs,SmoothColumnOn Ω f) (sb : ContDiffOn ℝ ∞ b Ω)
    (χ : X₀ → ℝ) (growthχ : Function.HasTemperateGrowth χ) (a : A₀) :
    ∃ f : Full → ℂ,Function.HasTemperateGrowth f ∧ ∀ p∈cutMaterialBox K L,∀ Y : X₀,
      f=ᶠ[𝓝 (p,Y)] nativeCutSlow basis j μ G frame strength H ξ fs b D χ a := by
  let U := cutMaterialOpen Ω O
  have ou : IsOpen U := isOpen_univ.prod ((isOpen_univ.prod opΩ).prod op)
  let mark := cutMaterialParam (Z:=Z) (n:=n)
  let obs := cutMaterialObs (Z:=Z) (n:=n)
  let view := mark.prod obs
  have mi : MapsTo mark U Ω := fun _ hp => hp.2.1.2
  have oi : MapsTo obs U O := fun _ hp => hp.2.2
  have vi : MapsTo view U (Ω ×ˢ O) := fun _ hp => ⟨mi hp,oi hp⟩
  let rows (u : Terms fs) (p : Aug) := markedReceiverRow basis j μ G frame strength H ξ
    (fs.get u.1) D a u.2 (view p)
  let col (u : Fin fs.length) (i : I₀) (p : Aug) := cutCovectorRow D H (fs.get u) i (mark p)
  let geom (l i : I₀) (p : Aug) := cutNormalEntry basis j μ G frame strength (obs p) a l i
  have rs (u) : SmoothCoefficientsOn U (rows u) := by
    have s := markedReceiverRow_regular basis j μ α G frame strength H ξ _ D Ω O op phys imm hf ht normal sH
      symm pos sξ (sf _ (fs.get_mem u.1)) a u.2
    exact fun e => (s e).comp view.contDiff.contDiffOn vi
  have cs (u i) : SmoothCoefficientsOn U (col u i) := fun e =>
    (cutCovectorRow_smooth D H (fs.get u) Ω sH symm pos (sf _ (fs.get_mem u)) i e).comp mark.contDiff.contDiffOn mi
  have gs (l i) : ContDiffOn ℝ ∞ (geom l i) U :=
    (cutNormalEntry_smooth basis j μ α G frame strength O op phys imm hf ht normal a l i).comp obs.contDiff.contDiffOn oi
  let q := ContinuousLinearMap.fst ℝ Aug X₀
  let y := ContinuousLinearMap.snd ℝ Aug X₀
  let ρ := (ContinuousLinearMap.fst ℝ ℝ P₀).comp q
  let h := (cutRatio (Z:=Z) (n:=n)).comp q
  let d (t : Full) := h t*T.extend (fun p => b (mark p)) t.1
  let rp := n*(D+1)
  let cp := n*D
  let F (t : Full) := ∑ u : Terms fs,(h t:ℂ)^positiveGrade fs u.1*(d t:ℂ)^u.2.val*
    receiverBoxExtension rp (rows u) T.cutoff t
  let C (i : I₀) (t : Full) := ∑ u : Fin fs.length,(h t:ℂ)^positiveGrade fs u*
    receiverBoxExtension cp (col u i) T.cutoff t
  let g (t : Full) := χ (ρ t • y t)
  let dg (l : I₀) (t : Full) := fderiv ℝ χ (ρ t • y t) (e₀ l)
  let Zc (f : Full → ℝ) := fun t => (f t:ℂ)
  have zc {f : Full → ℝ} (s : Function.HasTemperateGrowth f) : Function.HasTemperateGrowth (Zc f) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp s
  have hd := h.hasTemperateGrowth.mul (local_growth T ou _ (sb.comp mark.contDiff.contDiffOn mi))
  have atCut := ρ.hasTemperateGrowth.smul y.hasTemperateGrowth
  have hg := growthχ.comp atCut
  have hdg (l) : Function.HasTemperateGrowth (dg l) :=
    apply_growth ((d_growth growthχ).comp atCut) (Function.HasTemperateGrowth.const (e₀ l))
  have Fg : Function.HasTemperateGrowth F := Function.HasTemperateGrowth.sum (fun u _ =>
    (((zc h.hasTemperateGrowth).pow _).mul ((zc hd).pow _)).mul
      (receiverBoxExtension_growth rp (rows u) U ou (rs u) T.cutoff T.smooth T.compact T.supported))
  have Cg (i) : Function.HasTemperateGrowth (C i) := Function.HasTemperateGrowth.sum (fun u _ =>
    ((zc h.hasTemperateGrowth).pow _).mul
      (receiverBoxExtension_growth cp (col u i) U ou (cs u i) T.cutoff T.smooth T.compact T.supported))
  let f (t : Full) := (g t:ℂ)*F t+(d t:ℂ)*(ρ t:ℂ)*∑ l,∑ i,
    (dg l t:ℂ)*(T.extend (geom l i) t.1:ℂ)*C i t
  have fg : Function.HasTemperateGrowth f := ((zc hg).mul Fg).add (((zc hd).mul (zc ρ.hasTemperateGrowth)).mul
    (Function.HasTemperateGrowth.sum fun l _ => Function.HasTemperateGrowth.sum fun i _ =>
      (((zc (hdg l)).mul (zc (local_growth T ou _ (gs l i)))).mul (Cg i))))
  refine ⟨f,fg,?_⟩
  intro p hp Y
  have inU : p∈U := T.body_in (T.includes hp)
  have one : T.cutoff=ᶠ[𝓝 p] fun _ => 1 :=
    (T.openBody.mem_nhds (T.includes hp)).mono fun _ h => T.plateau h
  have modelRow (u : Terms fs) := receiverBoxExtension_germ rp (rows u) U ou
    (fun _ _ => rebasePolynomial_degree ..) T.cutoff inU one Y
  have modelCol (u : Fin fs.length) (i : I₀) := receiverBoxExtension_germ cp (col u i) U ou
    (fun _ _ => rebasePolynomial_degree ..) T.cutoff inU one Y
  filter_upwards [Filter.eventually_all.mpr modelRow,Filter.eventually_all.mpr
    (fun u => Filter.eventually_all.mpr (modelCol u)),continuous_fst.continuousAt.eventually
    (T.openBody.mem_nhds (T.includes hp))] with t er ec ht
  simp only [f,nativeCutSlow,receiverAmplitude,cutCovectorPolynomial,d,F,C,NativeMaterialBuffer.extend,T.plateau ht,
    one_smul,er,ec]
  rfl

/-- Positive damping is bought from the original anisotropic matrices.
Mixed derivatives include the ρ variable, also at ρ=0, without asking
for any smoothness of a future path ρ(d). -/
theorem exists_native_cut_energy_price (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (K Ω : Set Z) (L O : Set X₀) (ck : IsCompact K) (cl : IsCompact L)
    (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K⊆Ω) (lo : L⊆O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    (D m N : ℕ) (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sf : ∀ f∈fs,SmoothColumnOn Ω f) (sb : ContDiffOn ℝ ∞ b Ω) (sw : ContDiffOn ℝ ∞ weight Ω)
    (χ : X₀ → ℝ) (growthχ : Function.HasTemperateGrowth χ) (i l : I₀) :
    let E := nativeCutEnergy basis j μ G frame strength H ξ fs b weight D χ i l
    ∃ c>0,∃ C>0, Integrable (fun Y : X₀ => C*Real.exp (-c*‖Y‖^2)) ∧
      ∀ p∈cutMaterialBox K L,∀ Y : X₀,
        (∀ a,ContDiffAt ℝ ∞ (nativeCutSlow basis j μ G frame strength H ξ fs b D χ a) (p,Y)) ∧
        ContDiffAt ℝ ∞ E (p,Y) ∧ ∀ v≤m,‖Y‖^N*‖iteratedFDeriv ℝ v E (p,Y)‖≤C*Real.exp (-c*‖Y‖^2) := by
  intro E
  let K' := cutMaterialBox K L
  let U := cutMaterialOpen Ω O
  have compact : IsCompact K' := isCompact_Icc.prod ((isCompact_Icc.prod ck).prod cl)
  have ou : IsOpen U := isOpen_univ.prod ((isOpen_univ.prod opΩ).prod op)
  have inside : K'⊆U := fun _ ht => ⟨mem_univ _,⟨mem_univ _,ko ht.2.1.2⟩,lo ht.2.2⟩
  obtain ⟨T⟩ := exists_nativeMaterialBuffer K' U compact ou inside
  choose F fg fEq using nativeCutSlow_tempered basis j μ α G frame strength K Ω L O opΩ op ko lo T
    phys imm hf ht normal H ξ fs b D sH sξ symm pos sf sb χ growthχ
  let mark := cutMaterialParam (Z:=Z) (n:=n)
  have mi : MapsTo mark U Ω := fun _ hp => hp.2.1.2
  have pull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Z → V} (s : ContDiffOn ℝ ∞ g Ω) :
      ContDiffOn ℝ ∞ (fun p => g (mark p)) U := s.comp mark.contDiff.contDiffOn mi
  obtain ⟨A,Q,ag,qg,quad,eq⟩ := cut_energy_tempered_model K' U ou T
    (H ∘ mark) (ξ ∘ mark) (fun p => p.2.1.1*b (mark p)) (weight ∘ mark) (fun v w => pull (sH v w)) (pull sξ)
    ((cutRatio (Z:=Z) (n:=n)).contDiff.contDiffOn.mul (pull sb)) (pull sw) cutReceiverLift i l _ F fg
    (fun p hp Y a => fEq a p hp Y)
  obtain ⟨_,_,c,cp,floor⟩ := exists_primary_carrier_material_prices K ck H ξ
    (fun a l => (sH a l).continuousOn.mono ko) (sξ.continuousOn.mono ko)
    (fun p hp => symm p (ko hp)) (fun p hp => pos p (ko hp))
  have bounded (p : Aug) (hp : p∈K') (Y : X₀) : (2*c)*‖Y‖^2≤Q (p,Y) := by
    rw [quad p hp Y]
    linarith [(floor (mark p) hp.2.1.2).2 Y]
  obtain ⟨C,hC,fee⟩ := gaussian_mixed_moment A Q ag qg K' compact (show 0<2*c by positivity) bounded m N
  refine ⟨c,cp,C,hC,(integrable_floor_gaussian n cp).const_mul C,?_⟩
  intro p hp Y
  have e : E=ᶠ[𝓝 (p,Y)] fun t => A t*Real.exp (-Q t) := eq p hp Y
  refine ⟨fun a => (fg a).1.contDiffAt.congr_of_eventuallyEq (fEq a p hp Y).symm,
    (ag.1.mul qg.1.neg.exp).contDiffAt.congr_of_eventuallyEq e,?_⟩
  intro v hv
  rw [(e.iteratedFDeriv ℝ v).eq_of_nhds]
  simpa only [show 2*c/2=c by ring] using fee p hp Y v hv

end MaterialWindow

section HermitianRead

variable {Z S τ M ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype ι] {k : ℕ}
local notation "N₀" => E k
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) ι n M
local notation "P₀" => (ℝ × Z) × X₀
local notation "Aug" => ℝ × P₀
local notation "Full" => Aug × X₀

/-- Identifies the dephased energy with the two actual global chart
fields. The cutoff radius may be inside, on, or outside its transition.
The derivative assumption is on the explicit native amplitude and is
provided on the common buffer by the preceding moment purchase. -/
theorem placed_cut_hermitian (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    (D : ℕ) (p : Z) (symm : (H p).transpose=H p) (pos : (phaseImaginaryWeight (H p)).PosDef)
    (hb : 0<b p) (h : ℝ) (hh : 0<h) (vs : List Col₀)
    (same : fs.map (fun f => f p)=normalizeHistory (b p:ℂ) vs) (degree : ∀ u : Fin vs.length,∀ i,(vs.get u i).totalDegree≤D)
    (site : Site) (s : ι) (χ η : X₀ → ℝ) (sc : ContDiff ℝ ∞ χ) (ρ : ℝ) (z x : X₀)
    (B : PositiveForwardMaterial site s j μ G frame strength (H p) symm pos (ξ p) vs χ η ρ z ⟨h*b p,mul_pos hh hb⟩)
    (sm : ∀ a,DifferentiableAt ℝ (nativeCutSlow basis j μ G frame strength H ξ fs b D χ a)
      ((ρ,((h,p),x)),primaryOffset z (h*b p) x)) (i l : I₀) :
    nativeCutEnergy basis j μ G frame strength H ξ fs b weight D χ i l ((ρ,((h,p),x)),primaryOffset z (h*b p) x)=
      weight p*((1/2:ℝ)*(inner ℝ (fderiv ℝ B.placed.nativeReal x (e₀ i)) (fderiv ℝ B.placed.nativeReal x (e₀ l))+
        inner ℝ (fderiv ℝ B.placed.nativeImag x (e₀ i)) (fderiv ℝ B.placed.nativeImag x (e₀ l)))) := by
  let d := h*b p
  let u : Aug := (ρ,((h,p),x))
  let Y := primaryOffset z d x
  let F := nativeCutSlow basis j μ G frame strength H ξ fs b D χ
  let fiber (a : A₀) := fun t : X₀ × X₀ => F a ((ρ,((h,p),t.1)),t.2)
  let V (im : Bool) := if im then B.placed.nativeImag else B.placed.nativeReal
  have reg (a) : DifferentiableAt ℝ (fiber a) (x,Y) := by
    let e := fun t : X₀ × X₀ => (((ρ,((h,p),t.1)):Aug),t.2)
    exact (sm a).comp (x,Y) (show DifferentiableAt ℝ e (x,Y) by fun_prop)
  have read (im a) : (fun y => V im y a)=ᶠ[𝓝 x] fun y =>
      channelRead im (receiverCochannel (H p) (ξ p) z d (fiber a) y) := Filter.Eventually.of_forall (positive_forward_cut_read basis j μ G frame strength H ξ
    fs b D p symm pos hb h hh vs same degree site s χ η sc ρ z B im a)
  have slot := receiver_hermitian_of_channels (H p) (ξ p) z x d (mul_pos hh hb) symm fiber reg V read i l
  let width := fun v : Aug => v.2.1.1*b v.2.1.2
  have velocity (a i) : mixedSlowVelocity cutReceiverLift (fun v : Aug => H v.2.1.2)
      (fun v => ξ v.2.1.2) width (F a) (u,Y) i=receiverVelocity (H p) (ξ p) d (fiber a) x Y i := by
    have eq : (fun t : X₀ × X₀ => F a (u+cutReceiverLift (t.1-x),t.2))=fiber a := by
      funext t
      have e : u+cutReceiverLift (t.1-x)=(ρ,((h,p),t.1)) := by simp [cutReceiverLift,receiverLift,u]
      rw [e]
    simpa only [eq] using mixedSlowVelocity_read cutReceiverLift (fun v : Aug => H v.2.1.2)
      (fun v => ξ v.2.1.2) width (F a) u x Y i (sm a)
  change weight p*((1/2:ℝ)*∑ a,_)*Real.exp (-(2*primaryDamping (H p) Y))=_
  simp_rw [velocity]
  have matchGram : (1/2:ℝ)*(inner ℝ (fderiv ℝ B.placed.nativeReal x (e₀ i)) (fderiv ℝ B.placed.nativeReal x (e₀ l))+
    inner ℝ (fderiv ℝ B.placed.nativeImag x (e₀ i)) (fderiv ℝ B.placed.nativeImag x (e₀ l)))=
      receiverEnergyRows (H p) (ξ p) d fiber x Y i l*Real.exp (-(2*primaryDamping (H p) Y)) := slot
  rw [matchGram]
  unfold receiverEnergyRows
  ring

end HermitianRead

section ZeroAndTail

variable {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype τ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] {k : ℕ}
local notation "N₀" => E k
local notation "P₀" => (ℝ × Z) × X₀
local notation "Aug" => ℝ × P₀
local notation "Full" => Aug × X₀

/-- Off the scaled support the full dephased energy is zero on a
neighborhood in all variables, even if the physical observer happens
to leave the chart buffer. The cutoff derivative is zero on that
neighborhood too. -/
theorem nativeCutEnergy_zero_germ (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    (D : ℕ) (χ : X₀ → ℝ) (i l : I₀) {t : Full} (outside : t.1.1 • t.2∉tsupport χ) :
    nativeCutEnergy basis j μ G frame strength H ξ fs b weight D χ i l=ᶠ[𝓝 t] fun _ => 0 := by
  let g := fun t : Full => t.1.1 • t.2
  have cont : Continuous g := (continuous_fst.comp continuous_fst).smul continuous_snd
  have near := (notMem_tsupport_iff_eventuallyEq.mp outside)
  have pos (a : A₀) : nativeCutSlow basis j μ G frame strength H ξ fs b D χ a=ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [near.comp_tendsto cont.continuousAt,near.fderiv.comp_tendsto cont.continuousAt] with u zero dz
    simp only [g,fderiv_const] at zero dz
    simp [nativeCutSlow,zero,dz]
  filter_upwards [Filter.eventually_all.mpr pos,Filter.eventually_all.mpr (fun a => (pos a).fderiv)] with u hv hd
  simp [nativeCutEnergy,mixedSlowEnergy,mixedSlowVelocity,hv,hd]

/-- Convert a preselected polynomial moment into the original cutoff
tail, without losing the remaining integrable Gaussian. -/
theorem radius_moment_bound (Y : X₀) (ρ v A : ℝ) (N : ℕ) (hr : 0≤ρ) (hv : 0≤v)
    (annulus : 1≤‖ρ • Y‖) (moment : ‖Y‖^N*v≤A) : v≤ρ^N*A := by
  have large : 1≤ρ*‖Y‖ := by simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] using annulus
  calc
    v ≤ (ρ*‖Y‖)^N*v := le_mul_of_one_le_left hv (one_le_pow₀ large)
    _ = ρ^N*(‖Y‖^N*v) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left moment (pow_nonneg hr _)

end ZeroAndTail

section Matching

variable {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype τ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] {k : ℕ}
local notation "N₀" => E k
local notation "P₀" => (ℝ × Z) × X₀
local notation "Aug" => ℝ × P₀
local notation "Full" => Aug × X₀

/-- Exact germ of the full tensor when the scaled point is in the
inner plateau. All derivatives of the real cutoff are included before
reducing the germ to the unit cutoff. -/
theorem nativeCutEnergy_plateau (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    (D : ℕ) (χ : X₀ → ℝ) (one : ∀ y : X₀,‖y‖<1 → χ y=1) (i l : I₀) {t : Full}
    (hit : ‖t.1.1 • t.2‖<1) :
    nativeCutEnergy basis j μ G frame strength H ξ fs b weight D χ i l=ᶠ[𝓝 t]
      nativeCutEnergy basis j μ G frame strength H ξ fs b weight D (fun _ => 1) i l := by
  let g := fun t : Full => t.1.1 • t.2
  have cont : Continuous g := (continuous_fst.comp continuous_fst).smul continuous_snd
  have near : χ=ᶠ[𝓝 (g t)] fun _ => 1 :=
    (continuous_norm.continuousAt.eventually_lt continuousAt_const hit).mono one
  have pos (a : A₀) : nativeCutSlow basis j μ G frame strength H ξ fs b D χ a=ᶠ[𝓝 t]
      nativeCutSlow basis j μ G frame strength H ξ fs b D (fun _ => 1) a := by
    filter_upwards [near.comp_tendsto cont.continuousAt,near.fderiv.comp_tendsto cont.continuousAt] with u eq de
    simp only [g,fderiv_const] at eq de
    simp only [nativeCutSlow,eq,de,fderiv_const]
  filter_upwards [Filter.eventually_all.mpr pos,Filter.eventually_all.mpr (fun a => (pos a).fderiv)] with u hv hd
  simp only [nativeCutEnergy,mixedSlowEnergy,mixedSlowVelocity,hv,hd]

/-- A single price for every component of the finite Hermitian Taylor
polynomial at the center. The direction grows linearly with Y. The
Gaussian absorbs that growth after the required outer power is reserved. -/
theorem centered_taylor_moment {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (E : P × X₀ → ℝ) (K : Set P) (m q N : ℕ) (c C : ℝ) (hc : 0<c) (hC : 0≤C)
    (jets : ∀ p∈K,∀ Y : X₀,∀ k≤m+q,‖Y‖^N*‖iteratedFDeriv ℝ k E (p,Y)‖≤C*Real.exp (-c*‖Y‖^2)) :
    ∃ A≥0,∀ p∈K,∀ Y : X₀,∀ w : P × X₀,‖w‖≤1+‖Y‖ → ∀ k≤m,
      ‖Y‖^N*‖frechetTaylor (iteratedFDeriv ℝ k E) q (p,Y) w‖≤A*Real.exp (-(c/2)*‖Y‖^2) := by
  let B := (q.factorial:ℝ)*Real.exp (1+1/(2*c))
  let A := ((q+1:ℕ):ℝ)*(C*B)
  refine ⟨A,by dsimp [A,B]; positivity,?_⟩
  intro p hp Y w hw k hk
  have offset : 1≤1+‖Y‖ := by linarith [norm_nonneg Y]
  let term (r : ℕ) := ((r.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ r (iteratedFDeriv ℝ k E) (p,Y) (fun _ => w)
  have estimate (r : ℕ) (hr : r≤q) : ‖Y‖^N*‖term r‖≤C*B*Real.exp (-(c/2)*‖Y‖^2) := by
    let J := iteratedFDeriv ℝ r (iteratedFDeriv ℝ k E) (p,Y)
    have cost := J.le_opNorm (fun _ => w)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at cost
    have wbound : ‖w‖^r≤(1+‖Y‖)^q :=
      (pow_le_pow_left₀ (norm_nonneg _) hw _).trans (pow_le_pow_right₀ offset hr)
    have cap : ‖Y‖^N*‖J‖≤C*Real.exp (-c*‖Y‖^2) := by
      dsimp [J]
      rw [material_jet_tower_norm]
      exact jets p hp Y _ (by omega)
    have frac : ‖(r.factorial:ℝ)⁻¹‖≤1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.succ_le_of_lt r.factorial_pos))
    have termBound : ‖term r‖≤‖J‖*(1+‖Y‖)^q := by
      rw [term,norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) frac).trans
        (cost.trans (mul_le_mul_of_nonneg_left wbound (norm_nonneg _)))
    calc
      _ ≤ ‖Y‖^N*(‖J‖*(1+‖Y‖)^q) := mul_le_mul_of_nonneg_left termBound (by positivity)
      _ ≤ (C*Real.exp (-c*‖Y‖^2))*(1+‖Y‖)^q := by rw [← mul_assoc]; gcongr
      _ = C*((1+‖Y‖)^q*Real.exp (-c*‖Y‖^2)) := by ring
      _ ≤ C*(B*Real.exp (-(c/2)*‖Y‖^2)) := mul_le_mul_of_nonneg_left (absorb_gaussian_power q hc _ (norm_nonneg _)) hC
      _ = _ := by ring
  change ‖Y‖^N*‖∑ r ∈ Finset.range (q+1),term r‖≤_
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _r ∈ Finset.range (q+1),C*B*Real.exp (-(c/2)*‖Y‖^2) := Finset.sum_le_sum
      fun r hr => estimate r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
    _ = _ := by simp [A,mul_assoc]

end Matching

section AllOffsets

variable {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
local notation "N₀" => E k
local notation "P₀" => (ℝ × Z) × X₀
local notation "Aug" => ℝ × P₀
local notation "Full" => Aug × X₀

/-- One compact physical flight radius and one joint price for every
offset. The result compares the actual cut positions' energy with the
uncut center Taylor polynomial. In the outer region the actual jet
itself has any preselected power of ρ. The hypotheses involve only the
original finite transport columns and the open physical geometry. -/
theorem exists_all_offset_cut_hermitian (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (K Ω : Set Z) (centers O : Set X₀) (ck : IsCompact K) (cz : IsCompact centers)
    (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K⊆Ω) (inside : centers⊆O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    (D m q N : ℕ) (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sf : ∀ f∈fs,SmoothColumnOn Ω f) (sb : ContDiffOn ℝ ∞ b Ω) (sw : ContDiffOn ℝ ∞ weight Ω)
    (χ : X₀ → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ) (one : ∀ y : X₀,‖y‖<1 → χ y=1)
    (i l : I₀) :
    let A := nativeCutEnergy basis j μ G frame strength H ξ fs b weight D χ i l
    let E := nativeCutEnergy basis j μ G frame strength H ξ fs b weight D (fun _ => 1) i l
    ∃ flight>0,∃ c>0,∃ C>0,∀ p∈K,∀ z∈centers,∀ h∈Icc (0:ℝ) 1,∀ ρ∈Ioc (0:ℝ) 1,
      b p∈Icc (0:ℝ) 1 → |h*b p/ρ|≤flight → ∀ Y : X₀,
      let x := z+(h*b p) • Y
      let v : Aug := (0,((1,0),b p • Y))
      let t : Full := ((ρ,((h,p),x)),Y)
      (∀ a,ContDiffAt ℝ ∞ (nativeCutSlow basis j μ G frame strength H ξ fs b D χ a) t) ∧
      ∀ k≤m,(1≤‖ρ • Y‖ → ‖iteratedFDeriv ℝ k A t‖≤C*ρ^N*Real.exp (-c*‖Y‖^2)) ∧
        ‖iteratedFDeriv ℝ k A t-frechetTaylor (iteratedFDeriv ℝ k E) q ((ρ,((0,p),z)),Y) (h • (v,0))‖≤
          C*(h^(q+1)+ρ^N)*Real.exp (-c*‖Y‖^2) := by
  intro A E
  obtain ⟨L,cl,zL,lo⟩ := exists_compact_between cz op inside
  obtain ⟨tube⟩ := exists_gaussianSourceTube centers (tsupport χ) (interior L) cz cc isOpen_interior zL
  let K' := cutMaterialBox K L
  have buy (f : X₀ → ℝ) (g : Function.HasTemperateGrowth f) (ord moment : ℕ) :=
    exists_native_cut_energy_price basis j μ α G frame strength K Ω L O ck cl opΩ op ko lo phys imm hf ht normal
      H ξ fs b weight D ord moment sH sξ symm pos sf sb sw f g i l
  obtain ⟨cA,cAp,CA,CAp,_,cut⟩ := buy χ (cc.hasTemperateGrowth sc) m N
  obtain ⟨cF,cFp,CF,CFp,_,free⟩ := buy (fun _ => 1) (Function.HasTemperateGrowth.const 1) (q+1+m) 0
  obtain ⟨cB,cBp,CB,CBp,_,base⟩ := buy (fun _ => 1) (Function.HasTemperateGrowth.const 1) (m+q) N
  obtain ⟨R,hR,rem⟩ := compact_receiver_taylor_from_jets m q E K' cF CF cFp CFp.le (by
    intro w hw Y
    have e := (free w hw Y).2
    exact ⟨e.1,fun k hk => by simpa only [pow_zero,one_mul] using e.2 k hk⟩)
  obtain ⟨T,hT,poly⟩ := centered_taylor_moment E K' m q N cB CB cBp CBp.le
    (fun w hw Y => (base w hw Y).2.2)
  let c := min cA (min (cF/2) (cB/2))
  let C := 1+CA+R+T
  have cp : 0<c := lt_min cAp (lt_min (half_pos cFp) (half_pos cBp))
  have fees : CA≤C ∧ R≤C ∧ CA+T≤C := by dsimp [C]; constructor <;> first | constructor <;> linarith | linarith
  have subA : c≤cA := min_le_left .. 
  have subF : c≤cF/2 := (min_le_right ..).trans (min_le_left ..)
  have subB : c≤cB/2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨tube.cap,tube.positive,c,cp,C,by dsimp [C]; positivity,?_⟩
  intro p hp z hz h hh ρ hr hb scale Y x v t
  let start : Aug := (ρ,((0,p),z))
  have zbody : z∈L := interior_subset (zL hz)
  have startK : start∈K' := ⟨⟨hr.1.le,hr.2⟩,⟨⟨le_rfl,zero_le_one⟩,hp⟩,zbody⟩
  have flight (active : ρ • Y∈tsupport χ) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      z+s • ((h*b p) • Y)∈L := by
    have absS : |s*((h*b p)/ρ)|≤tube.cap := by
      rw [abs_mul,abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans scale
    have e := interior_subset (tube.flight (s*((h*b p)/ρ)) absS z (tube.centers hz) _ active)
    have identity : (s*((h*b p)/ρ))*ρ=s*(h*b p) := by field_simp [hr.1.ne']
    simpa only [smul_smul,identity] using e
  have endK (active : ρ • Y∈tsupport χ) : (ρ,((h,p),x))∈K' :=
    ⟨⟨hr.1.le,hr.2⟩,⟨hh,hp⟩,by simpa only [x,one_smul] using flight active 1 ⟨zero_le_one,le_rfl⟩⟩
  have quiet (off : ρ • Y∉tsupport χ) :
      ∀ a,nativeCutSlow basis j μ G frame strength H ξ fs b D χ a=ᶠ[𝓝 t] fun _ => 0 := by
    let g := fun t : Full => t.1.1 • t.2
    have hg : Continuous g := (continuous_fst.comp continuous_fst).smul continuous_snd
    have e : χ=ᶠ[𝓝 (g t)] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp off
    intro a
    filter_upwards [e.comp_tendsto hg.continuousAt,e.fderiv.comp_tendsto hg.continuousAt] with w hz hd
    simp only [g,fderiv_const] at hz hd
    simp [nativeCutSlow,hz,hd]
  have reg (a) : ContDiffAt ℝ ∞ (nativeCutSlow basis j μ G frame strength H ξ fs b D χ a) t := by
    by_cases active : ρ • Y∈tsupport χ
    · exact (cut _ (endK active) Y).1 a
    · exact contDiffAt_const.congr_of_eventuallyEq (quiet active a)
  have exp_le {s : ℝ} (sub : c≤s) : Real.exp (-s*‖Y‖^2)≤Real.exp (-c*‖Y‖^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg sub) (sq_nonneg _))
  have yy : 0≤ρ^N := pow_nonneg hr.1.le _
  have hy : 0≤h^(q+1) := pow_nonneg hh.1 _
  have vv : ‖v‖≤1+‖Y‖ := by
    have byn : ‖b p • Y‖≤‖Y‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hb.2
    simp only [v,Prod.norm_mk,norm_zero,norm_one,max_eq_left zero_le_one]
    exact max_le (by positivity) (max_le (by linarith [norm_nonneg Y]) (by linarith))
  have step : ‖h • (v,(0:X₀))‖≤1+‖Y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh.1,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh.2).trans vv
  refine ⟨reg,?_⟩
  intro k hk
  have ann (outside : 1≤‖ρ • Y‖) : ‖iteratedFDeriv ℝ k A t‖≤CA*ρ^N*Real.exp (-c*‖Y‖^2) := by
    by_cases active : ρ • Y∈tsupport χ
    · have a := radius_moment_bound Y ρ _ _ N hr.1.le (norm_nonneg _) outside ((cut _ (endK active) Y).2.2 k hk)
      exact a.trans (by nlinarith [mul_nonneg (mul_nonneg CAp.le yy) (sub_nonneg.mpr (exp_le subA))])
    · have e := nativeCutEnergy_zero_germ basis j μ G frame strength H ξ fs b weight D χ i l (t:=t) active
      rw [(e.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
      positivity
  refine ⟨fun outside => (ann outside).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right fees.1 yy) (Real.exp_pos _).le),?_⟩
  by_cases inner : ‖ρ • Y‖<1
  · have active : ρ • Y∈tsupport χ := subset_tsupport _ (by change χ (ρ • Y)≠0; rw [one _ inner]; exact one_ne_zero)
    have eq := nativeCutEnergy_plateau basis j μ G frame strength H ξ fs b weight D χ one i l (t:=t) inner
    rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds]
    have path (s : ℝ) : start+s • (h • v)=(ρ,((s*h,p),z+s • ((h*b p) • Y))) := by
      ext <;> simp [start,v,smul_smul,mul_assoc]
    have track (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : start+s • (h • v)∈K' := by
      rw [path]
      exact ⟨⟨hr.1.le,hr.2⟩,⟨⟨mul_nonneg hs.1 hh.1,mul_le_one₀ hs.2 hh.1 hh.2⟩,hp⟩,flight active s hs⟩
    have e := rem start v Y vv h hh.1 track k hk
    have ending : start+h • v=(ρ,((h,p),x)) := by simpa [x] using path 1
    rw [ending] at e
    exact e.trans (mul_le_mul (mul_le_mul fees.2.1 (le_add_of_nonneg_right yy) hy (by dsimp [C]; positivity))
      (exp_le subF) (Real.exp_pos _).le (by dsimp [C]; positivity))
  · have outside := le_of_not_gt inner
    have pt := poly start startK Y (h • (v,0)) step k hk
    have fee := radius_moment_bound Y ρ _ _ N hr.1.le (norm_nonneg _) outside pt
    apply (norm_sub_le ..).trans
    calc
      _ ≤ CA*ρ^N*Real.exp (-c*‖Y‖^2)+ρ^N*(T*Real.exp (-(cB/2)*‖Y‖^2)) := add_le_add (ann outside) fee
      _ ≤ (CA+T)*ρ^N*Real.exp (-c*‖Y‖^2) := by
        nlinarith [mul_nonneg (mul_nonneg yy hT) (sub_nonneg.mpr (exp_le subB))]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul fees.2.2 (le_add_of_nonneg_left hy) yy
        (by dsimp [C]; positivity)) (Real.exp_pos _).le

end AllOffsets

section OriginalLaws

/-- A change in the normalization of native additive Haar volume changes
its Gaussian integral. Integrability is invariant under that finite
positive change, including in dimension zero. -/
theorem native_gaussian_integrable (μ : Measure X₀) [μ.IsAddHaarMeasure] {c : ℝ} (hc : 0<c) :
    Integrable (fun Y : X₀ => Real.exp (-c*‖Y‖^2)) μ := by
  let K : TopologicalSpace.PositiveCompacts X₀ := ⟨⟨closedBall (0:X₀) 1,isCompact_closedBall ..⟩,by
    refine ⟨0,?_⟩
    exact (interior_maximal ball_subset_closedBall isOpen_ball) (mem_ball_self zero_lt_one)⟩
  have nonzero : (volume : Measure X₀) (K : Set X₀)≠0 := by
    apply ne_of_gt
    apply lt_of_lt_of_le (measure_ball_pos volume (0:X₀) zero_lt_one)
    exact measure_mono ball_subset_closedBall
  have finite : (volume : Measure X₀) (K : Set X₀)≠⊤ := K.isCompact.measure_lt_top.ne
  have v := integrable_floor_gaussian n hc
  rw [Measure.addHaarMeasure_unique (volume : Measure X₀) K] at v
  have canon := (integrable_smul_measure nonzero finite).mp v
  rw [Measure.addHaarMeasure_unique μ K]
  exact canon.smul_measure (K.isCompact.measure_lt_top.ne)

/-- The upper integral requires no global choice or measurability of
selected representatives outside the active set. The iterated Bochner
bound and the conditional integrability assertions use the very same
native normalization and the full mass of the original finite angles. -/
theorem native_law_volume_tail {Θ B : Type*} [MeasurableSpace Θ] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] (law : Measure Θ) [IsFiniteMeasure law]
    (native : Measure X₀) [native.IsAddHaarMeasure] (F : X₀ → Θ → B) (s c : ℝ) (hs : 0≤s) (hc : 0<c)
    (row : ∀ Y,∀ᵐ θ ∂law,‖F Y θ‖≤s*Real.exp (-c*‖Y‖^2)) :
    (∀ Y, (∫⁻ θ,ENNReal.ofReal ‖F Y θ‖ ∂law)≤ENNReal.ofReal (s*Real.exp (-c*‖Y‖^2))*law univ) ∧
    (∀ Y,AEStronglyMeasurable (F Y) law → Integrable (F Y) law) ∧
    Integrable (fun Y : X₀ => law.real univ*s*Real.exp (-c*‖Y‖^2)) native ∧
    ‖∫ Y, (∫ θ,F Y θ ∂law) ∂native‖≤
      law.real univ*s*(∫ Y : X₀,Real.exp (-c*‖Y‖^2) ∂native) := by
  have ig := native_gaussian_integrable native hc
  let fee := law.real univ*s
  have integr : Integrable (fun Y : X₀ => fee*Real.exp (-c*‖Y‖^2)) native := ig.const_mul fee
  have outer (Y : X₀) : ‖∫ θ,F Y θ ∂law‖≤fee*Real.exp (-c*‖Y‖^2) := by
    simpa only [fee,mul_comm,mul_assoc,mul_left_comm] using norm_integral_le_of_norm_le_const (row Y)
  refine ⟨?_,fun Y hm => (integrable_const _).mono' hm (row Y),integr,?_⟩
  · intro Y
    calc
      _ ≤ ∫⁻ _ : Θ,ENNReal.ofReal (s*Real.exp (-c*‖Y‖^2)) ∂law :=
        lintegral_mono_ae ((row Y).mono fun _ h => ENNReal.ofReal_le_ofReal h)
      _ = _ := lintegral_const _
  · have bound := norm_integral_le_of_norm_le integr (ae_of_all native outer)
    simpa only [integral_const_mul] using bound

variable {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
local notation "N₀" => E k
local notation "P₀" => (ℝ × Z) × X₀
local notation "Aug" => ℝ × P₀

/-- The original law uses one physical width for all its angles. The
normalization b of the transport may depend on the angle. Its positive
compact floor is selected prior to d, and the arbitrary original Haar
mass of the spatial Gaussian is retained in the bound. -/
theorem exists_measured_cut_receiver (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (K Ω : Set Z) (centers O : Set X₀) (ck : IsCompact K) (cz : IsCompact centers)
    (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K⊆Ω) (inside : centers⊆O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    (D m q N : ℕ) (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sf : ∀ f∈fs,SmoothColumnOn Ω f) (sb : ContDiffOn ℝ ∞ b Ω) (sw : ContDiffOn ℝ ∞ weight Ω)
    (width : ∀ p∈K,b p∈Ioc (0:ℝ) 1)
    (χ : X₀ → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ) (one : ∀ y : X₀,‖y‖<1 → χ y=1)
    (i l : I₀) :
    let A := nativeCutEnergy basis j μ G frame strength H ξ fs b weight D χ i l
    let E := nativeCutEnergy basis j μ G frame strength H ξ fs b weight D (fun _ => 1) i l
    ∃ r>0,∃ flight>0,∃ c>0,∃ C>0,∀ (Θ : Type*) [MeasurableSpace Θ] (law : Measure Θ) [IsFiniteMeasure law]
      (native : Measure X₀) [native.IsAddHaarMeasure] (key : Θ → Z), (∀ᵐ θ ∂law,key θ∈K) →
      ∀ z∈centers,∀ d∈Icc (0:ℝ) r,∀ ρ∈Ioc (0:ℝ) 1, |d/ρ|≤flight → ∀ k≤m,
      let a := fun Y θ => iteratedFDeriv ℝ k A ((ρ,((d/b (key θ),key θ),z+d • Y)),Y)
      let outer := fun Y θ => if 1≤‖ρ • Y‖ then a Y θ else 0
      let err := fun Y θ => a Y θ -
        frechetTaylor (iteratedFDeriv ℝ k E) q ((ρ,((0,key θ),z)),Y)
          ((d/b (key θ)) • (((0,((1,0),b (key θ) • Y)):Aug),0))
      let mass := law.real univ*(∫ Y : X₀,Real.exp (-c*‖Y‖^2) ∂native)
      ‖∫ Y, (∫ θ,outer Y θ ∂law) ∂native‖≤C*ρ^N*mass ∧
      ‖∫ Y, (∫ θ,err Y θ ∂law) ∂native‖≤C*((d/r)^(q+1)+ρ^N)*mass := by
  intro A E
  obtain ⟨r,hr,floor⟩ := ck.exists_forall_le' (sb.continuousOn.mono ko) (a:=0) (fun p hp => (width p hp).1)
  obtain ⟨flight,hf',c,hc,C,hC,buy⟩ := exists_all_offset_cut_hermitian basis j μ α G frame strength K Ω centers O
    ck cz opΩ op ko inside phys imm hf ht normal H ξ fs b weight D m q N sH sξ symm pos sf sb sw χ sc cc one i l
  refine ⟨r,hr,flight,hf',c,hc,C,hC,?_⟩
  intro Θ _ law _ native _ key support z hz d hd ρ hρ fit k hk a outer err mass
  have both (Y : X₀) : ∀ᵐ θ ∂law,
      ‖outer Y θ‖≤(C*ρ^N)*Real.exp (-c*‖Y‖^2) ∧
      ‖err Y θ‖≤(C*((d/r)^(q+1)+ρ^N))*Real.exp (-c*‖Y‖^2) := by
    filter_upwards [support] with θ hp
    let p := key θ
    have hb := width p hp
    have h : d/b p∈Icc (0:ℝ) 1 := ⟨div_nonneg hd.1 hb.1.le,(div_le_one hb.1).2 (hd.2.trans (floor p hp))⟩
    have eq : (d/b p)*b p=d := div_mul_cancel₀ d hb.1.ne'
    have read := (buy p hp z hz (d/b p) h ρ hρ ⟨hb.1.le,hb.2⟩ (by simpa only [eq] using fit) Y).2 k hk
    dsimp only at read
    rw [eq] at read
    refine ⟨?_,?_⟩
    · by_cases ann : 1≤‖ρ • Y‖
      · simpa only [outer,if_pos ann] using read.1 ann
      · simp only [outer,if_neg ann,norm_zero]
        positivity
    · exact read.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add_right (pow_le_pow_left₀ h.1 (div_le_div_of_nonneg_left hd.1 hr (floor p hp)) _) _) hC.le)
        (Real.exp_pos _).le)
  have tail := (native_law_volume_tail law native outer (C*ρ^N) c (by positivity) hc (fun Y => (both Y).mono
    fun _ h => h.1)).2.2.2
  have all := (native_law_volume_tail law native err (C*((d/r)^(q+1)+ρ^N)) c (by positivity) hc
    (fun Y => (both Y).mono fun _ h => h.2)).2.2.2
  simpa only [mass,mul_assoc,mul_comm,mul_left_comm] using And.intro tail all

end OriginalLaws
end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
