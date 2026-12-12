import CriticalEmbedding.Coefficients.NativeCubicFrameSlices
import CriticalEmbedding.Coefficients.NativeSignedCubicGroups
import CriticalEmbedding.SignedPencils.P03.NestedDefiniteFrames
import CriticalEmbedding.SignedPencils.P03.PhysicalDefinitePlanes

/-! # An original high node on the common signed frame

A small test subspace is embedded in the elected definite plane before
the pencil obstruction is applied. The finite coordinate pivots cover
every nonzero resulting direction. An exceptional-image price is paid
only for failure of the restricted Schur reading at high nodes.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

section Node

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def originalMaterialPivot (i : Fin (finrank ℝ X)) : CubicWitnessPivot X ℝ :=
  { read := (Module.finBasis ℝ X).coord i
    center := Module.finBasis ℝ X i
    normalized := by simp }

theorem originalMaterialPivot_nonzero (x : X) (hx : x≠0) :
    ∃ i : Fin (finrank ℝ X),(originalMaterialPivot i).read x≠0 := by
  by_contra! h
  apply hx
  apply (Module.finBasis ℝ X).equivFun.injective
  funext i
  have zero : (Module.finBasis ℝ X).coord i x=0 := h i
  simpa using zero

variable (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance nodeFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E)

private theorem scale_kernel_family {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (A : X →ₗ[ℝ] X →ₗ[ℝ] Y) (x : X) (t : ℝ) (ht : t≠0) :
    (A (t • x)).ker = (A x).ker := by
  rw [map_smul]
  ext y
  change t • A x y = 0 ↔ A x y = 0
  simp [ht]

theorem original_right_at_scale (x : X) (t : ℝ) (ht : t≠0) :
    rightAt W C (t • x)=rightAt W C x := by
  exact scale_kernel_family (rightKernelFamily W C) x t ht

def highRegisteredSchurFailure (P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (r : ℕ) : Set X :=
  {x | pivot.read x=1 ∧ r≤finrank ℝ (rightAt W C x) ∧ ¬Surjective (intrinsicTerminalSchur W P C x)}

/-- The zero-dimensional patch test gives literal avoidance of every
nonzero point of the exceptional image on the small test frame. -/
theorem ae_frame_avoids_high_images {t a : ℕ} (A : Set X) (charts : differentiableImageCover A a)
    (bill : a+t≤finrank ℝ X) :
    ∀ᵐ θ : RealChartSpace (finrank ℝ ((Fin t → ℝ) →L[ℝ] X)),∀ x∈(linearFrameCoordinates (Fin t → ℝ) X θ).range,
      x≠0 → x∉A := by
  have h := ae_full_frame_misses_cubic_images (k := t) (h := 0) A charts (by simpa using bill)
  filter_upwards [h] with θ avoid
  intro x inside ne
  have injective : Injective (fderiv ℝ (fun _ : RealChartSpace 0 => x) 0) :=
    fun y z _ => Subsingleton.elim y z
  obtain ⟨_,_,out⟩ := avoid univ (fun _ => x) 0 isOpen_univ (mem_univ _) contDiffAt_const injective
    (fun _ _ => ⟨ne,inside⟩)
  exact out

/-- A definite frame is selected in the same coordinate measure as the
cubic fiber and transverse Schur tests. Inside it, the small test frame
removes precisely the exceptional normalized high directions. -/
theorem original_high_node_on_common_frame {n k t a : ℕ}
    (hn : finrank ℝ X=n) (dimW : finrank ℝ W=2*n-1) (dimE : finrank ℝ E=n-1)
    (hC : Surjective C) (n96 : 96≤n) (sized : pencilTestDim 96 n+1≤t) (room : t≤k)
    (P : Submodule ℝ X) (τ : C.ker) (sign : ℝ)
    (definite : k≤signedInertiaIndex (kernelForm W C τ).toQuadraticMap sign)
    (charts : ∀ i : Fin (finrank ℝ X),
      differentiableImageCover (highRegisteredSchurFailure W C P (originalMaterialPivot i) 96) a)
    (cost : a+t≤finrank ℝ X)
    (extra : ((Fin k → ℝ) →L[ℝ] X) → Prop)
    (elected : ∀ᵐ θ : RealChartSpace (finrank ℝ ((Fin k → ℝ) →L[ℝ] X)),
      extra (linearFrameCoordinates (Fin k → ℝ) X θ)) :
    ∃ (T : (Fin k → ℝ) →L[ℝ] X) (S : Submodule ℝ X) (i : Fin (finrank ℝ X)) (u : X),
      extra T ∧ Injective T ∧ finrank ℝ T.range=k ∧ S≤T.range ∧ finrank ℝ S=t ∧
      u∈S ∧ (originalMaterialPivot i).read u=1 ∧ 0<sign*kernelForm W C τ u u ∧
      96≤finrank ℝ (rightAt W C u) ∧ Surjective (intrinsicTerminalSchur W P C u) := by
  let Q := (kernelForm W C τ).toQuadraticMap
  let V := Fin k → ℝ
  let V₀ := Fin t → ℝ
  have dims : finrank ℝ V₀≤finrank ℝ V := by simpa [V₀,V] using room
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp dims
  let inc : V₀ →L[ℝ] V := f.toContinuousLinearMap
  let bad (i : Fin (finrank ℝ X)) := highRegisteredSchurFailure W C P (originalMaterialPivot i) 96
  let small (L : V₀ →L[ℝ] X) := ∀ i x,x∈L.range → x≠0 → x∉bad i
  have smallAE : ∀ᵐ θ : RealChartSpace (finrank ℝ (V₀ →L[ℝ] X)),small (linearFrameCoordinates V₀ X θ) :=
    ae_all_iff.mpr (fun i => ae_frame_avoids_high_images (bad i) (charts i) cost)
  have nested := ae_nested_frame_restriction (X := X) (t := t) (k := k) inc hf small smallAE
  obtain ⟨«D»,dimD,signedD⟩ := exists_definite_testPlane_of_index Q sign definite
  have sameD : finrank ℝ «D»=finrank ℝ V := by simpa [V] using dimD
  obtain ⟨O,openO,nonempty,guard⟩ := exists_open_frames_from_definite_plane (Y := V) Q sign
    ∅ isClosed_empty (by simp) «D» sameD signedD (fun _ _ _ => notMem_empty _)
  let read := linearFrameCoordinates V X
  have pos := (openO.preimage read.continuous).measure_pos volume (nonempty.preimage read.surjective)
  obtain ⟨θ,inO,hT,hS⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos.ne'
    (ae_restrict_of_ae (elected.and nested))
  let T := read θ
  let L := T.comp inc
  let S := L.range
  obtain ⟨hTinj,hTdim,strict,_⟩ := guard T inO
  have zinj : Injective L := hTinj.comp hf
  have hs : finrank ℝ S=t := (LinearEquiv.ofInjective L.toLinearMap zinj).symm.finrank_eq.trans (by simp [V₀])
  have sub : S≤T.range := by rintro _ ⟨v,rfl⟩; exact ⟨inc v,rfl⟩
  obtain ⟨x,ne,rank,_⟩ := P02.heldStressPencil_corank96 W C hn dimW dimE hC n96 S (by omega)
  have nonzero : (x:X)≠0 := fun h => ne (Subtype.ext h)
  obtain ⟨j,live⟩ := originalMaterialPivot_nonzero (x:X) nonzero
  let pivot : CubicWitnessPivot X ℝ := originalMaterialPivot j
  let u := pivot.normalize (x:X)
  have hu : pivot.read u=1 := pivot.normalize_read _ live
  have une : u≠0 := pivot.normalize_ne_zero _ live
  have us : u∈S := S.smul_mem _ x.property
  have good : u∉bad j := hS j u us une
  have scaled : finrank ℝ (rightAt W C u)=finrank ℝ (rightAt W C (x:X)) :=
    congrArg (fun J : Submodule ℝ X => finrank ℝ J) (original_right_at_scale W C (x:X) _ (inv_ne_zero live))
  have high : 96≤finrank ℝ (rightAt W C u) := le_trans rank (le_of_eq scaled.symm)
  exact ⟨T,S,j,u,hT,hTinj,hTdim.trans (by simp [V]),sub,hs,us,hu,strict _ (sub us) une,high,
    Classical.byContradiction (fun h => good ⟨hu,high,h⟩)⟩

end Node

section GroupAssembly

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance assemblyFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E)

private theorem charts_at_sheet_dimension {τ : C.ker} {sign : ℝ} {S : Set X} {r h : ℕ}
    (Q : ExactSignedProjectiveSheet W C τ sign S r) (hd : Q.d=h) (an : AnalyticOnNhd ℝ Q.φ Q.U)
    (regular : Set X) (mem : ∀ y∈Q.U,Q.φ y∈regular) (β : J → X) (mask : J → ℝ)
    (charts : ∀ (U : Set (RealChartSpace h)) (φ : RealChartSpace h → X),IsOpen U → AnalyticOnNhd ℝ φ U →
      (∀ y∈U,Injective (fderiv ℝ φ y)) → (∀ y∈U,φ y∈regular) →
        ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask φ U I)) :
    ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask Q.φ Q.U I) := by
  subst h
  exact charts Q.U Q.φ Q.openU an (signed_projective_sheet_immersed W C Q an) mem

/-- A single high-node election supplies the normalized analytic sheet,
both genuine Schur submersions at every parameter, and the covering
charts for all cubic failures on this sheet. -/
theorem original_signed_sheet_of_two_incidence_covers {n a : ℕ}
    (topology : signedHighNodeThreshold96≤n)
    (hn : finrank ℝ X=n) (dimW : finrank ℝ W=2*n-1) (dimE : finrank ℝ E=n-1)
    (square : finrank ℝ C.ker=n) (hC : Surjective C) (P : Submodule ℝ X) (β : J → X) (mask : J → ℝ)
    (τ : C.ker) (sign : ℝ) (definite : n/9≤signedInertiaIndex (kernelForm W C τ).toQuadraticMap sign)
    (high : ∀ i : Fin (finrank ℝ X),differentiableImageCover
      (highRegisteredSchurFailure W C P (originalMaterialPivot i) 96) a)
    (cost : a+(pencilTestDim 96 n+1)≤n)
    (cubic : ∀ i : Fin (finrank ℝ X),differentiableImageCover
      (regularCubicFailures W C P (originalMaterialPivot i) 96 β mask) (n-1-96*96)) :
    ∃ («D» : Submodule ℝ X) (i : Fin (finrank ℝ X)),finrank ℝ «D»=n/9 ∧
    ∃ Q : ExactSignedProjectiveSheet W C τ sign (univ∩(«D»:Set X)∩{x | (originalMaterialPivot i).read x=1}) 96,
      Q.d=n/9-1-96*96 ∧ AnalyticOnNhd ℝ Q.φ Q.U ∧
      (∀ y∈Q.U,Surjective (intrinsicTerminalSchur W («D»⊓(originalMaterialPivot i).read.ker) C (Q.φ y))) ∧
      (∀ y∈Q.U,Surjective (intrinsicTerminalSchur W P C (Q.φ y))) ∧
      ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask Q.φ Q.U I) := by
  let k := n/9
  let h := k-1-96*96
  let piv := fun i : Fin (finrank ℝ X) => originalMaterialPivot (X := X) i
  let ready (T : (Fin k → ℝ) →L[ℝ] X) := (∀ x∈T.range,x≠0 → Surjective (intrinsicTerminalSchur W P C x) →
      Surjective (intrinsicTerminalSchur W T.range C x)) ∧
    ∀ i (U : Set (RealChartSpace h)) (φ : RealChartSpace h → X),IsOpen U → AnalyticOnNhd ℝ φ U →
      (∀ y∈U,Injective (fderiv ℝ φ y)) → (∀ y∈U,φ y∈regularCubicDirections W C P (piv i) 96) →
      (∀ y∈U,φ y∈T.range) → ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask φ U I)
  have aeReady : ∀ᵐ θ : RealChartSpace (finrank ℝ ((Fin k → ℝ) →L[ℝ] X)),ready (linearFrameCoordinates (Fin k → ℝ) X θ) :=
    ae_frame_slice_and_schur (k := k) (h := h) (d := n-1-96*96) (r := 96)
      W C P (square.trans hn.symm) piv β mask (by dsimp only [h,k]; omega) cubic
  obtain ⟨n96,room⟩ := signedHighNodeThreshold96_spec topology
  obtain ⟨T,S,j,u,both,_,dk,inD,_,us,normed,positive,rank,onP⟩ :=
    original_high_node_on_common_frame (k := k) (t := pencilTestDim 96 n+1)
      W C hn dimW dimE hC n96 le_rfl room P τ sign definite high
      (le_trans cost (le_of_eq hn.symm)) ready aeReady
  have une : u≠0 := fun eq => by rw [eq,map_zero] at normed; exact zero_ne_one normed
  have full := both.1 u (inD us) une onP
  obtain ⟨Q,dim,an,projective,registered⟩ := original_plane_signed_projective_sheet W C (square.trans hn.symm)
    T.range P (piv j) u (inD us) normed τ sign positive rank rfl full onP univ isOpen_univ (mem_univ _)
  have qd : Q.d=h := by
    have dimPlane : Q.d+1+96*96=k := dim.trans dk
    change Q.d=k-1-96*96
    omega
  let good := regularCubicDirections W C P (piv j) 96∩(T.range:Set X)
  have sheetMem (y) (hy : y∈Q.U) : Q.φ y∈good :=
    ⟨⟨(Q.onSheet y hy).2,Q.rightDimension y hy,registered y hy⟩,(Q.onSheet y hy).1.2⟩
  obtain ⟨I,c,⟨A⟩⟩ := charts_at_sheet_dimension W C Q qd an good sheetMem β mask
    (fun U φ openU analytic immersed localMem => both.2 j U φ openU analytic immersed
      (fun y hy => (localMem y hy).1) (fun y hy => (localMem y hy).2))
  exact ⟨T.range,j,dk,Q,qd,an,projective,registered,I,c,⟨A⟩⟩

/-- The two actual exceptional sets have distinct roles. Cubic failures
cost one dimension on an exact-96 sheet. Only the restricted-Schur
failures must be avoided altogether by the smaller topological test
plane. No separate high node, definite plane or transverse frame is an
input to this intersection. -/
theorem original_groups_of_two_incidence_covers {n a : ℕ} (tail : 1000000000000≤n)
    (topology : signedHighNodeThreshold96≤n)
    (hn : finrank ℝ X=n) (dimW : finrank ℝ W=2*n-1) (dimE : finrank ℝ E=n-1)
    (square : finrank ℝ C.ker=n) (hC : Surjective C) (P : Submodule ℝ X) (β : J → X) (mask : J → ℝ)
    (symm : ∀ Q : W,∀ v w : X,Q.val v w=Q.val w v)
    (double : ∀ v w : X,LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w)≤13603*(Nat.sqrt n+1))
    (minrank : ∀ Q : C.ker,Q≠0 → 97*n/100≤finrank ℝ (kernelForm W C Q).range)
    (τ : C.ker) (sign : ℝ) (definite : n/9≤signedInertiaIndex (kernelForm W C τ).toQuadraticMap sign)
    (high : ∀ i : Fin (finrank ℝ X),differentiableImageCover
      (highRegisteredSchurFailure W C P (originalMaterialPivot i) 96) a)
    (cost : a+(pencilTestDim 96 n+1)≤n)
    (cubic : ∀ i : Fin (finrank ℝ X),differentiableImageCover
      (regularCubicFailures W C P (originalMaterialPivot i) 96 β mask) (n-1-96*96)) :
    ∃ («D» : Submodule ℝ X) (i : Fin (finrank ℝ X)),finrank ℝ «D»=n/9 ∧
      signedCubicGroups W C hC τ sign (univ∩(«D»:Set X)∩{x | (originalMaterialPivot i).read x=1}) β mask n := by
  obtain ⟨«D»,j,dk,Q,qd,_,_,_,I,c,⟨A⟩⟩ := original_signed_sheet_of_two_incidence_covers W C
    topology hn dimW dimE square hC P β mask τ sign definite high cost cubic
  letI : Countable I := c
  obtain ⟨left,weak⟩ := signed_material_group_fees tail
  let sheet := univ∩(«D»:Set X)∩{x | (originalMaterialPivot (X := X) j).read x=1}
  have stressDim : finrank ℝ W=2*finrank ℝ X-1 := by rw [hn]; exact dimW
  have step := signedGroupStep_outside_cubic_bad_charts W C hC τ sign sheet β mask 96 (97*n/100)
    (n/(17*96)) (13603*(Nat.sqrt n+1)) Q A stressDim (square.trans hn.symm) symm
    (by decide) minrank double (by simpa only [qd,hn] using left) (by simpa only [qd] using weak)
  refine ⟨«D»,j,dk,Q,I,c,A,qd,?_⟩
  exact exists_independent_signed_groups W C hC τ sign (A.goodPart sheet) β mask 96 (n/(17*96)) step

end GroupAssembly

#print axioms original_right_at_scale
#print axioms ae_frame_avoids_high_images
#print axioms original_high_node_on_common_frame
#print axioms original_signed_sheet_of_two_incidence_covers
#print axioms original_groups_of_two_incidence_covers

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
