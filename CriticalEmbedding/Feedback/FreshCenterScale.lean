import CriticalEmbedding.Feedback.FreshCenterGraph

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology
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


open Manifold IsManifold Installation.PolarGap Installation.FirstJetClass
open scoped Classical InnerProductSpace
local notation "IM₀" => 𝓘(ℝ,X₀)

theorem fresh_center_gram_scale (A : X₀ →L[ℝ] Y₀)
    (inj : Function.Injective A) (s : ℝ) (sn : s ≠ 0) :
    let R := s • A
    (∀ y : Y₀, (R.adjoint.comp R).inverse (R.adjoint (s • y)) =
      (A.adjoint.comp A).inverse (A.adjoint y)) ∧
      ∀ v, freeGramRightInverse R (s • v) = freeGramRightInverse A v := by
  intro R
  have ir : Function.Injective R := by
    intro x y eq
    apply inj
    change s • A x = s • A y at eq
    simpa only [inv_smul_smul₀ sn] using congrArg (fun t : Y₀ => s⁻¹ • t) eq
  have ia := (frame_gram_positive_invertible A inj).2.2
  have ib := (frame_gram_positive_invertible R ir).2.2
  have adj (y : Y₀) : R.adjoint y = s • A.adjoint y := by
    apply ext_inner_left ℝ
    intro w
    rw [R.adjoint_inner_right,real_inner_smul_right,A.adjoint_inner_right]
    change inner ℝ (s • A w) y = _
    rw [real_inner_smul_left]
  constructor
  · intro y
    let v := (A.adjoint.comp A).inverse (A.adjoint y)
    have base : A.adjoint (A v) = A.adjoint y := ia.self_apply_inverse _
    apply ib.bijective.1
    rw [ib.self_apply_inverse]
    change R.adjoint (s • y) = R.adjoint (s • A v)
    rw [adj,adj,map_smul,map_smul,base]
  · intro v
    let x := (A.adjoint.comp A).inverse v
    have base : A.adjoint (A x) = v := ia.self_apply_inverse _
    have scaled : R (s⁻¹ • x) = A x := by
      change s • A (s⁻¹ • x) = A x
      rw [map_smul, smul_inv_smul₀ sn]
    have pre : (R.adjoint.comp R).inverse (s • v) = s⁻¹ • x := by
      apply ib.bijective.1
      rw [ib.self_apply_inverse,ContinuousLinearMap.comp_apply,scaled,adj,base]
    change R ((R.adjoint.comp R).inverse (s • v)) = A x
    rw [pre]
    exact scaled

variable {L M : Type*} [Fintype L] [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {idx : L}

private theorem fresh_site_jets :
    let e := site.chart idx
    let F := site.reference ∘ (e.symm:X₀→M)
    let B := site.G ∘ (e.symm:X₀→M)
    ∀ z∈e.target, fderiv ℝ B z = (site.scale:ℝ)⁻¹ • fderiv ℝ F z ∧
      firstJetNormal (fderiv ℝ B z)=firstJetNormal (fderiv ℝ F z) ∧
      ∀ u v,fderiv ℝ (fderiv ℝ B) z u v=(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z u v := by
  intro e F B
  have atlas : e∈IsManifold.maximalAtlas IM₀ ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart idx) (site.center idx) site.scale
  have smooth : ContDiffOn ℝ ∞ F e.target := fun y hy =>
    (((site.smooth (e.symm y)).comp y
      (contMDiffAt_symm_of_mem_maximalAtlas atlas hy)).contDiffAt).contDiffWithinAt
  have diff := smooth.fderiv_of_isOpen e.open_target (m:=∞) (by simp)
  have first : EqOn (fderiv ℝ B) (fun y=>(site.scale:ℝ)⁻¹ • fderiv ℝ F y) e.target := by
    intro y hy
    have hd := ((smooth.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.const_smul ((site.scale:ℝ)⁻¹)).fderiv
  intro z hz
  have hd := ((diff.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have second : fderiv ℝ (fderiv ℝ B) z=(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z :=
    ((first.eventuallyEq_of_mem (e.open_target.mem_nhds hz)).fderiv_eq).trans
      (hd.const_smul ((site.scale:ℝ)⁻¹)).fderiv
  refine ⟨first hz, ?_,fun u v=>congrArg (fun L => (L : X₀→L[ℝ] X₀→L[ℝ] Y₀) u v) second⟩
  unfold firstJetNormal
  rw [first hz]
  have range : LinearMap.range ((site.scale:ℝ)⁻¹ • fderiv ℝ F z).toLinearMap =
      LinearMap.range (fderiv ℝ F z).toLinearMap := by
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨(site.scale:ℝ)⁻¹ • v,map_smul _ _ _⟩
    · rintro ⟨v,rfl⟩
      refine ⟨(site.scale:ℝ) • v,?_⟩
      change (site.scale:ℝ)⁻¹ • (fderiv ℝ F z) ((site.scale:ℝ) • v)=_
      rw [map_smul,smul_smul,inv_mul_cancel₀ site.scale.property.ne',one_smul]
      rfl
  rw [range]


local notation "Eₓ" => (site.chart idx)
local notation "Bₓ" => (site.G ∘ ((Eₓ).symm:X₀→M))
local notation "Fₓ" => (site.reference ∘ ((Eₓ).symm:X₀→M))

/-- Division of the original physical reference by the actual chart rate
does not alter the material shape row, for the same moving frame. -/
theorem fresh_site_material (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    {O : Set X₀} (inside : O ⊆ (Eₓ).target)
    (normal : ∀ y ∈ O, ∀ v, frame y (strength y v) ∈ firstJetNormal (fderiv ℝ Fₓ y)) :
    EqOn (physicalMaterialShapeRow j site.slope Bₓ frame strength)
      (physicalMaterialShapeRow j site.σ Fₓ frame strength) O := by
  intro x hx
  have jet := fresh_site_jets (site:=site) (idx:=idx)
  have hess : ShapeResponse.rawHessian Bₓ x =
      (site.scale:ℝ)⁻¹ • ShapeResponse.rawHessian Fₓ x := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact (jet x (inside hx)).2.2 u v
  have row (l : Fin k) :
      normalizedNormalShapeRow site.slope Bₓ (physicalShapeColumns frame strength l) x =
      normalizedNormalShapeRow site.σ Fₓ (physicalShapeColumns frame strength l) x := by
    let col := physicalShapeColumns frame strength l
    have hF (y) (hy : y ∈ O) : col y ∈ firstJetNormal (fderiv ℝ Fₓ y) :=
      normal y hy (EuclideanSpace.single l 1)
    have hB (y) (hy : y ∈ O) : col y ∈ firstJetNormal (fderiv ℝ Bₓ y) := by
      rw [(jet y (inside hy)).2.1]
      exact hF y hy
    let Q := normalHessianPair («X»:=X₀) (H:=Y₀)
    have b : normalizedNormalShapeRow site.slope Bₓ col x =
        site.slope⁻¹ • Q (col x) (ShapeResponse.rawHessian Bₓ x) :=
      normalizedNormalShapeRow_eqOn_hessian site.slope Bₓ col hB hx
    have f : normalizedNormalShapeRow site.σ Fₓ col x =
        ((site.scale:ℝ)*site.slope)⁻¹ • Q (col x) (ShapeResponse.rawHessian Fₓ x) :=
      normalizedNormalShapeRow_eqOn_hessian site.σ Fₓ col hF hx
    refine b.trans (Eq.trans ?_ f.symm)
    rw [hess,map_smul,smul_smul,mul_inv_rev]
  apply ContinuousLinearMap.ext
  intro t
  ext i
  change integerFeedbackStressRead j
      (normalizedNormalShapeRow site.slope Bₓ (physicalShapeColumns frame strength i) x) t =
    integerFeedbackStressRead j
      (normalizedNormalShapeRow site.σ Fₓ (physicalShapeColumns frame strength i) x) t
  rw [row]

/-- The tangential and normal terms scale separately; no estimate on a
divided raw Hessian and no post-election change of observer is needed. -/
theorem fresh_site_rows (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    {O : Set X₀} (inside : O ⊆ (Eₓ).target)
    (normal : ∀ y ∈ O, ∀ v, frame y (strength y v) ∈ firstJetNormal (fderiv ℝ Fₓ y))
    (inj : ∀ y ∈ O, Function.Injective (fderiv ℝ Fₓ y))
    (a : A₀) :
    EqOn (fun x => nativeAmbientRows basis j site.slope Bₓ frame strength x a)
         (fun x => nativeAmbientRows basis j site.σ Fₓ frame strength x a) O ∧
    ∀ i : I₀, EqOn (freshQuadraticRow basis j site.slope Bₓ frame strength a i)
                   (freshQuadraticRow basis j site.σ Fₓ frame strength a i) O := by
  have mat := fresh_site_material (site:=site) (idx:=idx) j frame strength inside normal
  have raw (x : X₀) (hx : x ∈ O) :
      nativeAmbientRows basis j site.slope Bₓ frame strength x a =
      nativeAmbientRows basis j site.σ Fₓ frame strength x a := by
    unfold nativeAmbientRows normalSynthesisMap
    rw [mat hx]
  refine ⟨fun x hx => raw x hx,?_⟩
  intro i x hx
  obtain ⟨first,_,second⟩ := fresh_site_jets (site:=site) (idx:=idx) x (inside hx)
  have sn := site.scale.property.ne'
  obtain ⟨hproj,hlift⟩ := fresh_center_gram_scale (fderiv ℝ Fₓ x) (inj x hx)
    (site.scale:ℝ)⁻¹ (inv_ne_zero sn)
  have gamma (u v : X₀) : primaryChristoffel Bₓ x u v = primaryChristoffel Fₓ x u v := by
    unfold primaryChristoffel
    rw [first,second u v]
    exact hproj _
  have lc : packetLeviCivitaForm Bₓ (fun _ => e₀ i) x =
      packetLeviCivitaForm Fₓ (fun _ => e₀ i) x := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change inner ℝ (fderiv ℝ (fun _ : X₀ => e₀ i) x u) v +
      inner ℝ (fderiv ℝ (fun _ : X₀ => e₀ i) x v) u - 2 * inner ℝ (primaryChristoffel Bₓ x u v) (e₀ i) =
      inner ℝ (fderiv ℝ (fun _ : X₀ => e₀ i) x u) v +
      inner ℝ (fderiv ℝ (fun _ : X₀ => e₀ i) x v) u - 2 * inner ℝ (primaryChristoffel Fₓ x u v) (e₀ i)
    rw [gamma]
  have hs : homogeneousStress j Bₓ (fun _ => e₀ i) x =
      homogeneousStress j Fₓ (fun _ => e₀ i) x := by
    change (1/2:ℝ) • integerFeedbackStressRead j (packetLeviCivitaForm Bₓ (fun _ => e₀ i) x) =
      (1/2:ℝ) • integerFeedbackStressRead j (packetLeviCivitaForm Fₓ (fun _ => e₀ i) x)
    rw [lc]
  have ht : tangentialReceiver site.slope Bₓ x a i = tangentialReceiver site.σ Fₓ x a i := by
    have align : (site.scale:ℝ)⁻¹ • (site.σ • e₀ i) = site.slope • e₀ i := by
      change (site.scale:ℝ)⁻¹ • (((site.scale:ℝ)*site.slope) • e₀ i) = _
      rw [←mul_smul,inv_mul_cancel_left₀ sn]
    unfold tangentialReceiver
    rw [first,←align,hlift]
  unfold freshQuadraticRow
  rw [raw x hx,hs,ht]

/-- Transfer prices on the actual open observer, not by differentiating
pointwise coincidences at the sampled finite set. -/
theorem fresh_site_forcing (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    {O U : Set X₀} (op : IsOpen O) (live : U ⊆ O) (inside : O ⊆ (Eₓ).target)
    (normal : ∀ y ∈ O, ∀ v, frame y (strength y v) ∈ firstJetNormal (fderiv ℝ Fₓ y))
    (inj : ∀ y ∈ O, Function.Injective (fderiv ℝ Fₓ y))
    {w : Pos₀} {P Q : ℝ} (a : A₀)
    (raw : ForcingJet m w O U (fun x => nativeAmbientRows basis j site.slope Bₓ frame strength x a) P)
    (vel : ∀ i : I₀, ForcingJet m w O U
      ((w:ℝ)^2 • freshQuadraticRow basis j site.slope Bₓ frame strength a i) Q) :
    ForcingJet m w O U (fun x => nativeAmbientRows basis j site.σ Fₓ frame strength x a) P ∧
    ∀ i : I₀, ForcingJet m w O U
      ((w:ℝ)^2 • freshQuadraticRow basis j site.σ Fₓ frame strength a i) Q := by
  obtain ⟨A,B⟩ := fresh_site_rows (site:=site) (idx:=idx) basis j frame strength inside normal inj a
  refine ⟨ForcingJet.congr op live raw A.symm,fun i => ?_⟩
  apply ForcingJet.congr op live (vel i)
  intro x hx
  simp only [Pi.smul_apply,B i hx]

theorem fresh_site_marked (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    {O : Set X₀} (inside : O ⊆ (Eₓ).target)
    (normal : ∀ y ∈ O, ∀ v, frame y (strength y v) ∈ firstJetNormal (fderiv ℝ Fₓ y))
    (inj : ∀ y ∈ O, Function.Injective (fderiv ℝ Fₓ y))
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (f : Z → Col₀) («D» : ℕ)
    (a : A₀) (σ : Fin 3) (p : Z) (x : X₀) (hx : x ∈ O) :
    markedReceiverRow basis j site.slope Bₓ frame strength H ξ f «D» a σ (p,x) =
      markedReceiverRow basis j site.σ Fₓ frame strength H ξ f «D» a σ (p,x) := by
  obtain ⟨A,B⟩ := fresh_site_rows (site:=site) (idx:=idx) basis j frame strength inside normal inj a
  apply MvPolynomial.ext
  intro u
  have r := fresh_center_graph basis j site.slope Bₓ frame strength H ξ f «D» a σ x p 1 u
  have s := fresh_center_graph basis j site.σ Fₓ frame strength H ξ f «D» a σ x p 1 u
  dsimp only at r s
  simp only [Complex.ofReal_one,one_pow,one_mul] at r s
  have same := funext (fun i => B i hx)
  have ae := A hx
  dsimp only at ae
  exact r.trans (by rw [ae,same]; exact s.symm)

/-- Scale transfer on the genuine density, retaining both derivatives in
each velocity. Hence the same integrals enter the measured and the
undivided chart. No change of rank, address, width or weights. -/
theorem fresh_site_energy (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    {O : Set X₀} (op : IsOpen O) (inside : O ⊆ (Eₓ).target)
    (normal : ∀ y ∈ O, ∀ v, frame y (strength y v) ∈ firstJetNormal (fderiv ℝ Fₓ y))
    (inj : ∀ y ∈ O, Function.Injective (fderiv ℝ Fₓ y))
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))
    (b weight : Z → ℝ) («D» : ℕ) (i l : I₀) :
    EqOn (ratioReceiverEnergy basis j site.slope Bₓ frame strength H ξ fs b weight «D» i l)
      (ratioReceiverEnergy basis j site.σ Fₓ frame strength H ξ fs b weight «D» i l)
      {q | q.1.2 ∈ O} := by
  intro q hq
  let amp := fun (μ : ℝ) (G : X₀ → Y₀) =>
    mixedAmplitude (fun u : Terms fs => positiveGrade fs u.1) (fun u => u.2.val)
      (fun v : P₀ => v.1.1*b v.1.2) (fun v => v.1.1) (fun u a v =>
        markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) «D» a u.2 (v.1.2,v.2))
  have germ (a : A₀) : amp site.slope Bₓ a =ᶠ[𝓝 q] amp site.σ Fₓ a := by
    have reg : Continuous (fun t : J₀ => t.1.2) := continuous_snd.comp continuous_fst
    filter_upwards [reg.continuousAt (op.mem_nhds (show q.1.2 ∈ O from hq))] with t ht
    unfold amp mixedAmplitude
    apply Finset.sum_congr rfl
    intro u _
    dsimp only
    rw [fresh_site_marked (site:=site) (idx:=idx) basis j frame strength inside normal inj
      H ξ (fs.get u.1) «D» a u.2 t.1.1.2 t.1.2 ht]
  let read := fun (F : A₀ → J₀ → ℂ) =>
    mixedSlowEnergy receiverLift (fun v : P₀ => H v.1.2) (fun v => ξ v.1.2)
      (fun v => v.1.1*b v.1.2) (fun v => weight v.1.2) F i l q
  change read (amp site.slope Bₓ) = read (amp site.σ Fₓ)
  unfold read mixedSlowEnergy
  apply congrArg (fun t : ℝ => weight q.1.1.2 * ((1/2:ℝ)*t) *
    Real.exp (-(2*primaryDamping (H q.1.1.2) q.2)))
  apply Finset.sum_congr rfl
  intro a _
  simp only [mixedSlowVelocity,(germ a).eq_of_nhds,(germ a).fderiv_eq]

#print axioms fresh_center_gram_scale
#print axioms fresh_site_energy
end Native
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
