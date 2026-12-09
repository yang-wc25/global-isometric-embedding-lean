import CriticalEmbedding.SignedPencils.P03.SignedSheetCoordinates
import CriticalEmbedding.SignedPencils.P03.CubicBadSheetElection
import CriticalEmbedding.SignedPencils.P03.TransverseProjectiveSlice
import CriticalEmbedding.SignedPencils.P03.SignedGroupStepFromPoint
import CriticalEmbedding.SignedPencils.P03.CanonicalMaterialCubicCone

/-!
# The original signed projective sheet from its actual rank normal

The normalization is imposed inside the elected definite plane. Its
radial direction is already in the kernel of the actual Schur normal,
so removing that direction preserves surjectivity. The resulting chart
keeps a linear readout on the original direction space, the original
stress sign, and the original right kernel. It can be consumed directly
by the signed group election.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Filter Topology Submodule SignedPencilScratch
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open scoped ContDiff

section Normalization

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Remove the radial direction inside the actual allowed plane. The
normal rank is unchanged, and precisely one source dimension is lost. -/
theorem actual_plane_normalization_schur
    (A : X →L[ℝ] (X →L[ℝ] H)) (P : Submodule ℝ X) (u : P)
    (ell : StrongDual ℝ X) (hu : ell (u : X) = 1)
    (honto : Function.Surjective ((rankQNormalBlock (A u)).comp (A.comp P.subtypeL))) :
    let l := ell.comp P.subtypeL
    Function.Surjective ((rankQNormalBlock (A u)).comp
      (A.comp (P.subtypeL.comp l.ker.subtypeL))) ∧
      finrank ℝ l.ker + 1 = finrank ℝ P := by
  intro l
  let L := (rankQNormalBlock (A u)).comp (A.comp P.subtypeL)
  have hrad : L u = 0 := rankQBlockD_self (A u)
  have hl : l u = 1 := hu
  constructor
  · intro z
    obtain ⟨v,hv⟩ := honto z
    let w : l.ker := ⟨v-l v • u,by
      change l (v-l v • u) = 0
      rw [map_sub,map_smul,hl,smul_eq_mul,mul_one,sub_self]⟩
    refine ⟨w,?_⟩
    change L (v-l v • u) = z
    rw [map_sub,map_smul,hrad]
    apply ContinuousLinearMap.ext
    intro a
    apply Subtype.ext
    have h := congrArg (fun B : (A u).ker →L[ℝ] (A u).rangeᗮ => (B a : H)) hv
    simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply,Submodule.coe_sub,Submodule.coe_smul,
      Submodule.coe_zero,smul_zero,sub_zero] using h
  · have hs : Function.Surjective l := fun t => ⟨t • u,by
      rw [map_smul,hl,smul_eq_mul,mul_one]⟩
    have hd := l.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self] at hd
    omega

end Normalization

section SignedSheet

variable {X H E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The signed quadratic reading is continuous on the original covector
space even when the stress space was presented only algebraically. -/
theorem continuous_original_stress_sign
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (τ : C.ker) (s : ℝ) : Continuous (fun x : X => s * kernelForm W C τ x x) := by
  exact continuous_const.mul
    ((continuousFormRows (kernelForm W C τ)).continuous.clm_apply continuous_id)

/-- Construct the existing projective sheet structure from the actual
square pencil. The comparison of right kernels is an equality for the
original pencil, not a substitute family of matrices. The chosen plane,
normalization functional and open guard are all retained. -/
theorem exists_original_signed_projective_sheet
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (A : X →L[ℝ] (X →L[ℝ] H)) (hsquare : finrank ℝ X = finrank ℝ H)
    (hactual : ∀ x : X, finrank ℝ (rightAt W C x) = finrank ℝ (A x).ker)
    (P : Submodule ℝ X) (u : P) (ell : StrongDual ℝ X) (hu : ell (u : X) = 1)
    (τ : C.ker) (s : ℝ) (sheet : Set X) (hSheet : IsOpen sheet) (huSheet : (u : X) ∈ sheet)
    (hSign : 0 < s * kernelForm W C τ u u) {r : ℕ} (hr : finrank ℝ (A u).ker = r)
    (honto : Function.Surjective ((rankQNormalBlock (A u)).comp (A.comp P.subtypeL))) :
    ∃ D : ExactSignedProjectiveSheet W C τ s sheet r,
      D.d + r*r + 1 = finrank ℝ P ∧ D.ell = ell.toLinearMap ∧
      (∀ y ∈ D.U, D.φ y ∈ P) ∧ AnalyticOnNhd ℝ D.φ D.U ∧
      (∀ y ∈ D.U, Function.Surjective
        ((rankQNormalBlock (A (D.φ y))).comp (A.comp P.subtypeL))) := by
  let l := ell.comp P.subtypeL
  let T := l.ker
  let inc := P.subtypeL.comp T.subtypeL
  let shift : T → X := fun v => (u : X) + inc v
  have hshift : Continuous shift := continuous_const.add inc.continuous
  let G := {v : T | shift v ∈ sheet ∧
    0 < s * kernelForm W C τ (shift v) (shift v) ∧
    Function.Surjective ((rankQNormalBlock (A (shift v))).comp (A.comp P.subtypeL))}
  have hG : IsOpen G :=
    (hSheet.preimage hshift).inter
      ((isOpen_lt continuous_const ((continuous_original_stress_sign W C τ s).comp hshift)).inter
        ((isOpen_surjective_angular_normal (A.comp P.subtypeL)).preimage (A.continuous.comp hshift)))
  have hshift0 : shift 0 = (u : X) := by
    change (u : X) + inc 0 = (u : X)
    rw [map_zero,add_zero]
  have hG0 : (0 : T) ∈ G := by
    change shift 0 ∈ sheet ∧ 0 < s * kernelForm W C τ (shift 0) (shift 0) ∧ _
    rw [hshift0]
    exact ⟨huSheet,hSign,honto⟩
  obtain ⟨hN,hTdim⟩ := actual_plane_normalization_schur A P u ell hu honto
  have hTdim' : finrank ℝ T + 1 = finrank ℝ P := hTdim
  obtain ⟨d,hd,φ,read,U,O,hU,hU0,hO,hO0,hOG,hφ0,ha,hbij,hread,hback⟩ :=
    exists_exact_corank_sheet_coordinates (A u) hsquare hr (A.comp inc) hN G (hG.mem_nhds hG0)
  obtain ⟨Q,hQ⟩ := P.exists_isCompl
  obtain ⟨R,hR⟩ := T.exists_isCompl
  let π : X →L[ℝ] P := (P.projectionOnto Q hQ).toContinuousLinearMap
  let σ : P →L[ℝ] T := (T.projectionOnto R hR).toContinuousLinearMap
  have hπ (v : P) : π (v : X) = v := P.projectionOnto_apply_left hQ v
  have hσ (v : T) : σ (v : P) = v := T.projectionOnto_apply_left hR v
  let ψ : (Fin d → ℝ) → X := fun y => shift (φ y)
  let readX := read.comp (σ.comp π)
  let offset := -(readX (u : X))
  have hreadX (y) (hy : y ∈ U) : readX (ψ y) + offset = y := by
    change read (σ (π ((u : X) + ((φ y : P) : X)))) + (-(read (σ (π (u : X))))) = y
    rw [map_add,hπ u,hπ (φ y : P),map_add,hσ (φ y),map_add,hread y hy]
    abel
  have hψa : AnalyticOnNhd ℝ ψ U := fun y hy =>
    analyticAt_const.add ((inc.analyticAt (φ y)).comp (ha y hy))
  have hψmem (y) (hy : y ∈ U) : φ y ∈ O := (hbij.mapsTo hy).1
  have hψrank (y) (hy : y ∈ U) : finrank ℝ (A (ψ y)).ker = r := by
    have h := (hbij.mapsTo hy).2
    change finrank ℝ (A ((u : X) + inc (φ y))).ker = r
    rw [map_add]
    exact h
  let D : ExactSignedProjectiveSheet W C τ s sheet r := {
    d := d
    φ := ψ
    read := readX
    offset := offset
    ell := ell.toLinearMap
    U := U
    openU := hU
    nonemptyU := ⟨0,hU0⟩
    smooth := fun y hy => (hψa y hy).contDiffAt.contDiffWithinAt
    read_eq := hreadX
    normalized := by
      intro y hy
      change ell ((u : X) + ((φ y : P) : X)) = 1
      rw [map_add,hu]
      have hz : ell (((φ y : T) : P) : X) = 0 := (φ y).property
      rw [hz,add_zero]
    onSheet := fun y hy => (hOG (hψmem y hy)).1
    signed := fun y hy => (hOG (hψmem y hy)).2.1
    rightDimension := fun y hy => (hactual (ψ y)).trans (hψrank y hy) }
  refine ⟨D,by change d+r*r+1=finrank ℝ P; omega,rfl,?_,hψa,?_⟩
  · intro y hy
    exact P.add_mem u.property ((φ y : P).property)
  · intro y hy
    exact (hOG (hψmem y hy)).2.2

/-- Open the high-corank point within the same allowed plane, then choose
the projective coordinate on that actual point. No radial direction or
normal equation is added to the dimension budget. -/
theorem exists_original_signed_projective_sheet_below_high_point
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (A : X →L[ℝ] (X →L[ℝ] H)) (hsquare : finrank ℝ X = finrank ℝ H)
    (hactual : ∀ x : X, finrank ℝ (rightAt W C x) = finrank ℝ (A x).ker)
    (P : Submodule ℝ X) (u : P) (τ : C.ker) (s : ℝ)
    (sheet : Set X) (hSheet : IsOpen sheet) (huSheet : (u : X) ∈ sheet)
    (hSign : 0 < s * kernelForm W C τ u u) {k r : ℕ} (hr : r ≤ k)
    (hk : finrank ℝ (A u).ker = k)
    (honto : Function.Surjective ((rankQNormalBlock (A u)).comp (A.comp P.subtypeL))) :
    ∃ D : ExactSignedProjectiveSheet W C τ s sheet r,
      D.d + r*r + 1 = finrank ℝ P ∧ (∀ y ∈ D.U, D.φ y ∈ P) ∧
      AnalyticOnNhd ℝ D.φ D.U ∧
      (∀ y ∈ D.U, Function.Surjective
        ((rankQNormalBlock (A (D.φ y))).comp (A.comp P.subtypeL))) := by
  let shift : P → X := fun v => (u : X) + (v : X)
  have hshift : Continuous shift := continuous_const.add P.subtypeL.continuous
  let G := {v : P | shift v ∈ sheet ∧ 0 < s * kernelForm W C τ (shift v) (shift v)}
  have hG : IsOpen G := (hSheet.preimage hshift).inter
    (isOpen_lt continuous_const ((continuous_original_stress_sign W C τ s).comp hshift))
  have hG0 : (0 : P) ∈ G := by
    change (u : X) + ((0 : P) : X) ∈ sheet ∧ _
    simpa only [shift,Submodule.coe_zero,add_zero] using And.intro huSheet hSign
  obtain ⟨γ,hγ0,hγa,hnear⟩ := guarded_transverse_exact_corank_arc hr (A u) hsquare hk
    (A.comp P.subtypeL) honto G (hG.mem_nhds hG0)
  obtain ⟨t,hcor,hguard,hregular⟩ := hnear.exists
  let v : P := u + γ t
  have hAv : A (v : X) = A u + (A.comp P.subtypeL) (γ t) := by
    change A ((u : X)+(γ t : X)) = _
    exact map_add A (u : X) (γ t : X)
  have hvSheet : (v : X) ∈ sheet := hguard.1
  have hvSign : 0 < s * kernelForm W C τ v v := hguard.2
  have hvne : (v : X) ≠ 0 := by
    intro hz
    simpa [hz] using hvSign
  obtain ⟨ell,hell⟩ := Module.Projective.exists_dual_eq_one ℝ hvne
  obtain ⟨D,hd,he,hplane,han,hreg⟩ := exists_original_signed_projective_sheet (r := r)
    W C A hsquare hactual P v ell.toContinuousLinearMap hell τ s sheet hSheet hvSheet hvSign
    (by rw [hAv]; exact hcor) (by rw [hAv]; exact hregular)
  exact ⟨D,hd,hplane,han,hreg⟩

end SignedSheet

section MaterialPencil

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The stored readout itself proves that every projective sheet chart
is an immersion. This does not introduce an additional chart hypothesis. -/
theorem ExactSignedProjectiveSheet.immersive
    {W : Submodule ℝ (LinearMap.BilinForm ℝ X)} {C : W →ₗ[ℝ] E}
    {τ : C.ker} {s : ℝ} {sheet : Set X} {r : ℕ}
    (D : ExactSignedProjectiveSheet W C τ s sheet r) (y : Fin D.d → ℝ) (hy : y ∈ D.U) :
    Function.Injective (fderiv ℝ D.φ y) := by
  have hφ : DifferentiableAt ℝ D.φ y :=
    (D.smooth.contDiffAt (D.openU.mem_nhds hy)).differentiableAt (by simp)
  have he : (fun z => D.read (D.φ z)+D.offset) =ᶠ[𝓝 y] id := by
    filter_upwards [D.openU.mem_nhds hy] with z hz
    exact D.read_eq z hz
  have hd := (D.read.hasFDerivAt.comp y hφ.hasFDerivAt).add_const D.offset
  have hi : HasFDerivAt id (D.read.comp (fderiv ℝ D.φ y)) y :=
    hd.congr_of_eventuallyEq he.symm
  have heq := hi.unique (hasFDerivAt_id y)
  intro a b hab
  exact (DFunLike.congr_fun heq a).symm.trans
    ((congrArg D.read hab).trans (DFunLike.congr_fun heq b))

/-- The canonical Riesz representation is removed from the public
geometric inputs. The high node, the angular Schur map, the sign and
the resulting projective sheet all belong to the same held pencil. -/
theorem exists_material_signed_projective_sheet_below_high_point
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hsquare : finrank ℝ C.ker = finrank ℝ X)
    (P : Submodule ℝ X) (u : P) (τ : C.ker) (s : ℝ)
    (sheet : Set X) (hSheet : IsOpen sheet) (huSheet : (u : X) ∈ sheet)
    (hSign : 0 < s * kernelForm W C τ u u) {k r : ℕ} (hr : r ≤ k)
    (hk : finrank ℝ (rightAt W C u) = k)
    (honto : Function.Surjective (intrinsicTerminalSchur W P C u)) :
    ∃ D : ExactSignedProjectiveSheet W C τ s sheet r,
      D.d + r*r + 1 = finrank ℝ P ∧ (∀ y ∈ D.U, D.φ y ∈ P) ∧
      AnalyticOnNhd ℝ D.φ D.U ∧
      (∀ y ∈ D.U, Function.Surjective (intrinsicTerminalSchur W P C (D.φ y))) := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  letI : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ
  let A := materialKernelRieszPencil W C
  have hd : finrank ℝ X = finrank ℝ (CubicKernelCoordinates C.ker) :=
    hsquare.symm.trans (cubicKernelCoordinatesEquiv C.ker).finrank_eq
  have hactual (x : X) : finrank ℝ (rightAt W C x) = finrank ℝ (A x).ker := by
    rw [materialKernelRieszPencil_ker]
  obtain ⟨D,hD,hplane,ha,hreg⟩ := exists_original_signed_projective_sheet_below_high_point
    W C A hd hactual P u τ s sheet hSheet huSheet hSign hr
      ((hactual u).symm.trans hk) ((materialKernelRieszPencil_normal W C P u).mpr honto)
  refine ⟨D,hD,hplane,ha,?_⟩
  intro y hy
  exact (materialKernelRieszPencil_normal W C P (D.φ y)).mp (hreg y hy)

/-- The original held dimensions pay for squareness inside the same
geometric construction. In particular no rank assumption on an auxiliary
coefficient space is passed through to the sheet consumer. -/
theorem exists_held_signed_projective_sheet_below_high_point
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hC : Function.Surjective C) (hW : finrank ℝ W = 2*finrank ℝ X-1)
    (hE : finrank ℝ E = finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)
    (P : Submodule ℝ X) (u : P) (τ : C.ker) (s : ℝ)
    (sheet : Set X) (hSheet : IsOpen sheet) (huSheet : (u : X) ∈ sheet)
    (hSign : 0 < s * kernelForm W C τ u u) {k r : ℕ} (hr : r ≤ k)
    (hk : finrank ℝ (rightAt W C u) = k)
    (honto : Function.Surjective (intrinsicTerminalSchur W P C u)) :
    ∃ D : ExactSignedProjectiveSheet W C τ s sheet r,
      D.d + r*r + 1 = finrank ℝ P ∧ (∀ y ∈ D.U, D.φ y ∈ P) ∧
      AnalyticOnNhd ℝ D.φ D.U ∧
      (∀ y ∈ D.U, Function.Surjective (intrinsicTerminalSchur W P C (D.φ y))) := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  have hdim := C.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hC,finrank_top,hE,hW] at hdim
  have hsquare : finrank ℝ C.ker = finrank ℝ X := by omega
  exact exists_material_signed_projective_sheet_below_high_point W C hsquare P u τ s
    sheet hSheet huSheet hSign hr hk honto

end MaterialPencil

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.exists_original_signed_projective_sheet
#print axioms CriticalEmbedding.SignedPencils.P03.exists_original_signed_projective_sheet_below_high_point
#print axioms CriticalEmbedding.SignedPencils.P03.exists_held_signed_projective_sheet_below_high_point
