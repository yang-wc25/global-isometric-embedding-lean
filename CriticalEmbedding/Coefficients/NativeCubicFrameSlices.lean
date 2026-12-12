import CriticalEmbedding.Coefficients.NativeCubicPlaneSlices
import CriticalEmbedding.SignedPencils.P03.SchurPlaneTransversality

/-! # Cubic slicing in the full space of real material frames

A frame carrying a vector y to an exceptional direction is specified
by its restriction to a coordinate hyperplane and its value at y.
The coordinate selected for this reconstruction is nonzero at y.
This gives the very same Lebesgue coordinates as the transverse frame
election for the square pencil.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

section Frame

variable {k : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private abbrev FrameDomain (k : ℕ) := Fin k → ℝ
private abbrev axisRead (j : Fin k) : FrameDomain k →L[ℝ] ℝ := ContinuousLinearMap.proj j

private def axisDrop (j : Fin k) : FrameDomain k →L[ℝ] (axisRead j).ker :=
  ((ContinuousLinearMap.id ℝ (FrameDomain k))-(axisRead j).smulRight (Pi.single j 1)).codRestrict
    (axisRead j).ker fun v => by
    change (v j)-(axisRead j v) • (Pi.single j (1:ℝ) : FrameDomain k) j=0
    simp [axisRead]

private def solveFrame (j : Fin k) (y : FrameDomain k) (R : (axisRead j).ker →L[ℝ] X) (x : X) :
    FrameDomain k →L[ℝ] X :=
  R.comp (axisDrop j)+(axisRead j).smulRight ((y j)⁻¹ • (x-R (axisDrop j y)))

private theorem recoverFrame (j : Fin k) (T : FrameDomain k →L[ℝ] X) (y : FrameDomain k) (hy : y j≠0) :
    solveFrame j y (T.comp (axisRead j).ker.subtypeL) (T y)=T := by
  let e : FrameDomain k := Pi.single j 1
  have delta (v : FrameDomain k) : T ((axisDrop j v : (axisRead j).ker) : FrameDomain k)=T v-v j • T e := by
    change T (v-v j • e)=_
    rw [map_sub,map_smul]
  have col : (y j)⁻¹ • (T y-T ((axisDrop j y : (axisRead j).ker) : FrameDomain k))=T e := by
    rw [delta,sub_sub_cancel,smul_smul,inv_mul_cancel₀ hy,one_smul]
  apply ContinuousLinearMap.ext
  intro v
  change T ((axisDrop j v : (axisRead j).ker) : FrameDomain k)+v j •
    ((y j)⁻¹ • (T y-T ((axisDrop j y : (axisRead j).ker) : FrameDomain k)))=T v
  rw [col,delta,sub_add_cancel]

private theorem planeFrameDimension (j : Fin k) :
    finrank ℝ (FrameDomain k →L[ℝ] X)=k*finrank ℝ X ∧
      finrank ℝ ((axisRead j).ker →L[ℝ] X)=(k-1)*finrank ℝ X := by
  have hf : Surjective (axisRead j) := fun a => ⟨Pi.single j a,by simp [axisRead]⟩
  have rank := (axisRead j).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,Module.finrank_self] at rank
  have full : finrank ℝ (FrameDomain k)=k := by simp [FrameDomain]
  change 1+finrank ℝ (axisRead j).ker=finrank ℝ (FrameDomain k) at rank
  have small : finrank ℝ (axisRead j).ker=k-1 := by omega
  let d : (FrameDomain k →ₗ[ℝ] X) ≃ₗ[ℝ] (FrameDomain k →L[ℝ] X) := LinearMap.toContinuousLinearMap
  let t : ((axisRead j).ker →ₗ[ℝ] X) ≃ₗ[ℝ] ((axisRead j).ker →L[ℝ] X) := LinearMap.toContinuousLinearMap
  exact ⟨d.symm.finrank_eq.trans (by rw [Module.finrank_linearMap,full]),
    t.symm.finrank_eq.trans (by rw [Module.finrank_linearMap,small])⟩

private theorem solveFrame_differentiable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (j : Fin k) {O : Set Z} (y : Z → FrameDomain k) (R : Z → (axisRead j).ker →L[ℝ] X) (x : Z → X)
    (dy : DifferentiableOn ℝ y O) (dR : DifferentiableOn ℝ R O) (dx : DifferentiableOn ℝ x O)
    (nz : ∀ z∈O,y z j≠0) : DifferentiableOn ℝ (fun z => solveFrame j (y z) (R z) (x z)) O := by
  let B := fun z => (R z).comp (axisDrop j)
  have dB : DifferentiableOn ℝ B O := dR.clm_comp (differentiableOn_const (axisDrop j))
  have a : DifferentiableOn ℝ (fun z => ((y z) j)⁻¹) O :=
    ((axisRead j).differentiable.comp_differentiableOn dy).inv nz
  have col : DifferentiableOn ℝ (fun z => ((y z) j)⁻¹ • (x z-R z (axisDrop j (y z)))) O :=
    a.smul (dx.sub (dR.clm_apply ((axisDrop j).differentiable.comp_differentiableOn dy)))
  let push := (ContinuousLinearMap.smulRightL ℝ (FrameDomain k) X) (axisRead j)
  exact dB.add (push.differentiable.comp_differentiableOn col)

private theorem frameBudget {m d n h : ℕ} (j : Fin k) (small : m<d) (fee : d+k≤n+h) :
    m+k+(k-1)*n<k*n+h := by
  have kpos := j.isLt
  have sum : (k-1)*n+n=k*n := by
    conv_rhs => rw [show k=(k-1)+1 by omega,add_mul,one_mul]
  rw [←sum]
  omega

private abbrev FrameParamSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : ℕ) (j : Fin k) :=
  (RealChartSpace m × FrameDomain k) × ((axisRead j).ker →L[ℝ] X)

private def frameHostCoordinates (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] : RealChartSpace (finrank ℝ V) ≃L[ℝ] V :=
  (realRowCoordinates V).toContinuousLinearEquiv.symm

private theorem frameProductRank (V W : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] :
    finrank ℝ (V × W) = finrank ℝ V + finrank ℝ W := by
  rw [Module.finrank_prod]

private theorem frameParamBudget {m d h : ℕ} (j : Fin k) (small : m < d)
    (fee : d + k ≤ finrank ℝ X + h) :
    finrank ℝ (FrameParamSpace X m j) <
      finrank ℝ (FrameDomain k →L[ℝ] X) + finrank ℝ (RealChartSpace h) := by
  obtain ⟨total,off⟩ := planeFrameDimension (X := X) j
  have vdim : finrank ℝ (FrameParamSpace X m j) = m + k + (k-1)*finrank ℝ X := by
    have dim₁ : finrank ℝ (RealChartSpace m × FrameDomain k) = m + k := by
      rw [Module.finrank_prod]
      simp [RealChartSpace,FrameDomain]
    exact (frameProductRank (RealChartSpace m × FrameDomain k) ((axisRead j).ker →L[ℝ] X)).trans
      (congrArg₂ Nat.add dim₁ off)
  have hd : finrank ℝ (RealChartSpace h)=h := by simp [RealChartSpace]
  rw [vdim,total,hd]
  exact frameBudget j small fee

private theorem frameParamPreimage {m : ℕ} (j : Fin k) (T : FrameDomain k →L[ℝ] X)
    (f : RealChartSpace m → X) (O : Set (RealChartSpace m))
    (v : RealChartSpace m) (b : FrameDomain k) (x : X)
    (hv : v ∈ O) (hj : b j ≠ 0) (repr : f v = x) (same : T b = x) :
    let H := frameHostCoordinates (FrameParamSpace X m j)
    ∃ t, ((H t).1.1 ∈ O ∧ (H t).1.2 j ≠ 0) ∧ f (H t).1.1 = x ∧
      solveFrame j (H t).1.2 (H t).2 (f (H t).1.1) = T := by
  intro H
  let w : FrameParamSpace X m j := ((v,b),T.comp (axisRead j).ker.subtypeL)
  refine ⟨H.symm w, ?_⟩
  rw [H.apply_symm_apply]
  refine ⟨⟨hv,hj⟩,repr,?_⟩
  change solveFrame j b (T.comp (axisRead j).ker.subtypeL) (f v) = T
  rw [repr,←same,recoverFrame j T b hj]

private theorem frameInputDerivatives {Z U V R : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (H : Z ≃L[ℝ] (U × V) × R) {f : U → X} {O : Set U} (df : DifferentiableOn ℝ f O)
    (S : Set Z) (inside : ∀ t ∈ S, (H t).1.1 ∈ O) :
    DifferentiableOn ℝ (fun t => (H t).1.2) S ∧
    DifferentiableOn ℝ (fun t => (H t).2) S ∧
    DifferentiableOn ℝ (fun t => f (H t).1.1) S := by
  have dH : Differentiable ℝ H := H.differentiable
  exact ⟨dH.fst.snd.differentiableOn, dH.snd.differentiableOn,
    df.comp dH.fst.fst.differentiableOn inside⟩

private theorem frameOutputDerivative {V W Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (e : V ≃L[ℝ] W) {g : Z → V} {S : Set Z}
    (dg : DifferentiableOn ℝ g S) : DifferentiableOn ℝ (fun t => e (g t)) S :=
  e.differentiable.comp_differentiableOn dg

set_option maxHeartbeats 1000000 in
private theorem frameHostDiffOn {m p : ℕ} {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (j : Fin k)
    (H : Z ≃L[ℝ] FrameParamSpace X m j)
    (e : (FrameDomain k →L[ℝ] X) ≃L[ℝ] RealChartSpace p)
    {O : Set (RealChartSpace m)} {f : RealChartSpace m → X}
    (df : DifferentiableOn ℝ f O) :
    let chartDomain := {v : Z | (H v).1.1 ∈ O ∧ (H v).1.2 j ≠ 0}
    let x := fun v => f (H v).1.1
    DifferentiableOn ℝ (fun v => e (solveFrame j (H v).1.2 (H v).2 (x v))) chartDomain ∧
      DifferentiableOn ℝ x chartDomain := by
  intro chartDomain x
  have reads := frameInputDerivatives (U := RealChartSpace m) (V := FrameDomain k)
    (R := (axisRead j).ker →L[ℝ] X) (Z := Z) H df chartDomain (fun _ hv => hv.1)
  have dg := solveFrame_differentiable j (fun v => (H v).1.2) (fun v => (H v).2) x
    reads.1 reads.2.1 reads.2.2 (fun _ hv => hv.2)
  exact ⟨frameOutputDerivative (V := FrameDomain k →L[ℝ] X) (W := RealChartSpace p)
    (Z := Z) e dg, reads.2.2⟩

private theorem ae_project_miss {I : Type*} [Countable I] {p h : ℕ}
    (m : I → ℕ) (chartDomain : ∀ i, Set (RealChartSpace (m i)))
    (F : ∀ i, RealChartSpace (m i) → RealChartSpace p)
    (G : ∀ i, RealChartSpace (m i) → X)
    (budget : ∀ i, m i < p + finrank ℝ (RealChartSpace h))
    (dF : ∀ i, DifferentiableOn ℝ (F i) (chartDomain i))
    (dG : ∀ i, DifferentiableOn ℝ (G i) (chartDomain i))
    (S : Set X) (R : RealChartSpace p → X → Prop)
    (lift : ∀ θ x, x ∈ S → R θ x → ∃ i t, t ∈ chartDomain i ∧ F i t = θ ∧ G i t = x) :
    ∀ᵐ θ : RealChartSpace p, ∀ (U : Set (RealChartSpace h)) (φ : RealChartSpace h → X)
      (z : RealChartSpace h), IsOpen U → z ∈ U → ContDiffAt ℝ ∞ φ z →
      Injective (fderiv ℝ φ z) → (∀ y ∈ U, R θ (φ y)) → ∃ y ∈ U, φ y ∉ S := by
  filter_upwards [ae_joint_fibers_avoid_immersed_patches
    (T := RealChartSpace h) m chartDomain F G budget dF dG] with θ outside
  intro U φ z ho hz sm inj hr
  obtain ⟨y,hy,miss⟩ := outside U φ z ho hz sm inj
  refine ⟨y,hy,fun bad => ?_⟩
  obtain ⟨i,t,ht,hF,hG⟩ := lift θ _ bad (hr y hy)
  exact miss i t ht hF hG

set_option maxHeartbeats 950000 in
/-- Almost every original frame admits no immersed h-dimensional
patch of exceptional nonzero directions in its range. The parameter
is the complete frame, including all changes of basis and scale. -/
theorem ae_full_frame_misses_cubic_images {d h : ℕ} (S : Set X) (cover : differentiableImageCover S d)
    (fee : d+k≤finrank ℝ X+h) :
    ∀ᵐ θ : RealChartSpace (finrank ℝ (FrameDomain k →L[ℝ] X)),
      let T := linearFrameCoordinates (FrameDomain k) X θ
      ∀ (U : Set (RealChartSpace h)) (φ : RealChartSpace h → X) (z : RealChartSpace h),IsOpen U → z∈U →
        ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) → (∀ y∈U,φ y≠0 ∧ φ y∈T.range) →
        ∃ y∈U,φ y∉S := by
  obtain ⟨I,c,m,O,f,small,diff,hit⟩ := cover
  letI : Countable I := c
  let A := I × Fin k
  let E (a : A) := FrameParamSpace X (m a.1) a.2
  let dim (a : A) := finrank ℝ (E a)
  let host (a : A) := frameHostCoordinates (FrameParamSpace X (m a.1) a.2)
  let dom (a : A) := {v : RealChartSpace (dim a) | (host a v).1.1∈O a.1 ∧ (host a v).1.2 a.2≠0}
  let param := linearFrameCoordinates (FrameDomain k) X
  let dir (a : A) (v : RealChartSpace (dim a)) := f a.1 (host a v).1.1
  let frame (a : A) (v : RealChartSpace (dim a)) :=
    param.symm (solveFrame a.2 (host a v).1.2 (host a v).2 (dir a v))
  have both (a : A) := frameHostDiffOn (X := X) (m := m a.1)
    (Z := RealChartSpace (dim a)) a.2 (host a) param.symm (diff a.1)
  have budget (a : A) : dim a<finrank ℝ (FrameDomain k →L[ℝ] X)+finrank ℝ (RealChartSpace h) :=
    frameParamBudget (X := X) a.2 (small a.1) fee
  refine ae_project_miss (h := h) (I := A) (p := finrank ℝ (FrameDomain k →L[ℝ] X))
    dim dom frame dir budget (fun a => (both a).1) (fun a => (both a).2) S
    (fun θ x => x ≠ 0 ∧ x ∈ (param θ).range) ?_
  intro θ x fail inRange
  let T := param θ
  obtain ⟨i,v,hv,repr⟩ := hit _ fail
  obtain ⟨ne,b,same⟩ := inRange
  have active : ∃ j,b j≠0 := by
    by_contra! allZero
    have zero : b=0 := funext allZero
    exact ne (same.symm.trans (by rw [zero,map_zero]))
  obtain ⟨j,hj⟩ := active
  obtain ⟨t,fits,dest,recov⟩ := frameParamPreimage j T (f i) (O i) v b x hv hj repr same
  exact ⟨(i,j),t,fits,(congrArg param.symm recov).trans (param.symm_apply_apply θ),dest⟩

end Frame

section RegularFrames

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E J F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J] [Countable F]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance frameFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E) (P : Submodule ℝ X) {k d h r : ℕ}

private theorem frame_normal_onto {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : X →L[ℝ] (X →L[ℝ] V)) (T : (Fin k → ℝ) →L[ℝ] X)
    (y : Fin k → ℝ) (S : Submodule ℝ X)
    (step : Surjective ((rankQNormalBlock (A (T y))).comp A) →
      Surjective ((rankQNormalBlock (A (T y))).comp (A.comp T)))
    (onS : Surjective ((rankQNormalBlock (A (T y))).comp (A.comp S.subtypeL))) :
    Surjective ((rankQNormalBlock (A (T y))).comp (A.comp T.range.subtypeL)) := by
  have ambient : Surjective ((rankQNormalBlock (A (T y))).comp A) := by
    intro w
    obtain ⟨v,hv⟩ := onS w
    exact ⟨v.val,hv⟩
  intro w
  obtain ⟨v,hv⟩ := step ambient w
  exact ⟨⟨T v,⟨v,rfl⟩⟩,hv⟩

set_option maxHeartbeats 700000 in
private theorem frame_transverse_at_registered (square : finrank ℝ C.ker=finrank ℝ X) :
    ∀ᵐ θ : RealChartSpace (finrank ℝ ((Fin k → ℝ) →L[ℝ] X)),
      let T := linearFrameCoordinates (Fin k → ℝ) X θ
      ∀ x∈T.range,x≠0 → Surjective (intrinsicTerminalSchur W P C x) →
        Surjective (intrinsicTerminalSchur W T.range C x) := by
  let B := originalDirectionOperator W C
  filter_upwards [ae_linearFrame_transverse_actual_pencil (k := k) B] with θ trans
  intro T x inside hx onto
  obtain ⟨y,rfl⟩ := inside
  have hy : y≠0 := fun h => hx (by rw [h,map_zero])
  have hP := (original_schur_normal_onto_iff W C square P (T y)).mpr onto
  exact (original_schur_normal_onto_iff W C square T.range (T y)).mp
    (frame_normal_onto (V := CubicKernelCoordinates (Module.Dual ℝ C.ker)) B T y P (trans y hy) hP)

/-- One full-rank frame parameter pays all nominated projective
normalizations and also retains the transverse Schur differential
on the range of this very frame. -/
theorem ae_frame_slice_and_schur (square : finrank ℝ C.ker=finrank ℝ X)
    (piv : F → CubicWitnessPivot X ℝ) (β : J → X) (mask : J → ℝ)
    (fee : d+k≤finrank ℝ X+h)
    (cover : ∀ j,differentiableImageCover (regularCubicFailures W C P (piv j) r β mask) d) :
    ∀ᵐ θ : RealChartSpace (finrank ℝ ((Fin k → ℝ) →L[ℝ] X)),
      let T := linearFrameCoordinates (Fin k → ℝ) X θ
      (∀ x∈T.range,x≠0 → Surjective (intrinsicTerminalSchur W P C x) →
        Surjective (intrinsicTerminalSchur W T.range C x)) ∧
      ∀ j (U : Set (RealChartSpace h)) (φ : RealChartSpace h → X),
        IsOpen U → AnalyticOnNhd ℝ φ U → (∀ y∈U,Injective (fderiv ℝ φ y)) →
        (∀ y∈U,φ y∈regularCubicDirections W C P (piv j) r) → (∀ y∈U,φ y∈T.range) →
          ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask φ U I) := by
  have all := ae_all_iff.mpr (fun j : F => ae_full_frame_misses_cubic_images
    (k := k) (d := d) (h := h) (regularCubicFailures W C P (piv j) r β mask) (cover j) fee)
  filter_upwards [all,frame_transverse_at_registered (k := k) W C P square] with θ misses transverse
  intro T
  refine ⟨transverse,?_⟩
  intro j U φ openU analytic immersed regular inPlane
  apply actual_bad_charts_of_dense_good W C β mask square U openU φ analytic (fun y hy => (regular y hy).2.1)
  intro V openV ne sub
  obtain ⟨z,hz⟩ := ne
  have rangeWitness (v) (hv : v∈V) : φ v≠0 ∧ φ v∈T.range := by
    refine ⟨?_,inPlane v (sub hv)⟩
    intro zero
    have normed := (regular v (sub hv)).1
    rw [zero,map_zero] at normed
    exact zero_ne_one normed
  obtain ⟨y,hy,good⟩ := misses j V φ z openV hz (analytic z (sub hz)).contDiffAt (immersed z (sub hz)) rangeWitness
  exact ⟨y,hy,fun fail => good ⟨regular y (sub hy),fail⟩⟩

end RegularFrames

#print axioms ae_full_frame_misses_cubic_images
#print axioms ae_frame_slice_and_schur

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
