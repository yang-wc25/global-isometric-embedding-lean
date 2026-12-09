import CriticalEmbedding.SignedPencils.P03.DirectionReadingStrata
import CriticalEmbedding.SignedPencils.P03.CubicBadSheetElection

/-! # Independent direction tuples on an immersed projective branch

A left inverse of the derivative gives an open linear reading of the
branch. In that open set the full reading incidence and all previously
selected left stresses have measure zero. Repeating the election
preserves the complete right and left frames at each material point.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Filter Topology MeasureTheory GlobalEmbedding.Paper SignedPencilScratch
open scoped ContDiff

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)

local instance directionTupleHeldFormsAddCommGroup : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- A single point on the branch keeps both its full direction reading
map injective modulo L and its actual left kernel disjoint from H. -/
theorem exists_projective_direction_independent_of_spans
    (hW : finrank ℝ W = 2*finrank ℝ X-1)
    (hsym : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (J R : ℕ) (hsingle : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J)
    (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    {d : ℕ} (U : Set (RealChartSpace d)) (hU : IsOpen U) (hne : U.Nonempty)
    (φ : RealChartSpace d → X) (hφ : ContDiffOn ℝ ∞ φ U) (hi : ∀ z ∈ U,Function.Injective (fderiv ℝ φ z))
    (ell : StrongDual ℝ X) (hn : ∀ z ∈ U,ell (φ z)=1)
    (H : Submodule ℝ C.ker) (L : Submodule ℝ (Module.Dual ℝ W))
    (hleft : finrank ℝ H + finrank ℝ X < d+R) (hright : finrank ℝ L + J < d) :
    ∃ z ∈ U, Disjoint H (leftAt W C (φ z)) ∧
      ∀ v : X, materialDirectionReading W (φ z) v ∈ L → v = 0 := by
  classical
  obtain ⟨z₀,hz₀⟩ := hne
  obtain ⟨read₀,hread⟩ := (fderiv ℝ φ z₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hi z₀ hz₀))
  let read := read₀.toContinuousLinearMap
  let g := read ∘ φ
  have hφ₀ := hφ.contDiffAt (hU.mem_nhds hz₀)
  have hd := read.hasFDerivAt.comp z₀ (hφ₀.differentiableAt (by simp)).hasFDerivAt
  have hsur : Function.Surjective (fderiv ℝ g z₀) := by
    rw [hd.fderiv]
    exact fun y => ⟨y,DFunLike.congr_fun hread y⟩
  have hsm : ContDiffAt ℝ ∞ g z₀ := read.contDiff.contDiffAt.comp z₀ hφ₀
  have hmap := (hsm.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsur)
  obtain ⟨V,hVU,hVo,hzV⟩ := mem_nhds_iff.mp
    (show g '' U ∈ 𝓝 (g z₀) from hmap ▸ image_mem_map (hU.mem_nhds hz₀))
  obtain ⟨I,hI,m,Z,γ,hcharts,hcover⟩ := directionReading_projective_cover W hW hsym L J hsingle hdouble
  letI : Countable I := hI
  let Z' := fun i => Z i ∩ {z | ell (γ i z) ≠ 0}
  let β := fun (i : I) (z : RealChartSpace (m i)) => read ((ell (γ i z))⁻¹ • γ i z)
  have hβ (i : I) : DifferentiableOn ℝ (β i) (Z' i) := by
    have hγ := ((hcharts i).2.1.differentiableOn (by simp)).mono (show Z' i ⊆ Z i from inter_subset_left)
    exact read.differentiable.comp_differentiableOn
      (((ell.differentiable.comp_differentiableOn hγ).inv (fun _ hx => hx.2)).smul hγ)
  letI : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ
  let F := RealChartSpace (finrank ℝ C.ker)
  let e : C.ker ≃ₗ[ℝ] F := (finBasis ℝ C.ker).equivFun
  letI : NormedAddCommGroup C.ker := NormedAddCommGroup.induced C.ker F e e.injective
  letI : NormedSpace ℝ C.ker := NormedSpace.induced ℝ C.ker F e
  let rows : C.ker →ₗ[ℝ] (X →L[ℝ] StrongDual ℝ X) := continuousFormRows.comp (kernelForm W C)
  let Q : C.ker →L[ℝ] X →L[ℝ] StrongDual ℝ X :=
    { toLinearMap := rows
      cont := by
        with_unfolding_all
          exact LinearMap.continuous_of_finiteDimensional
            (𝕜 := ℝ) (E := C.ker) (F' := X →L[ℝ] StrongDual ℝ X) rows }
  have hR (q : H) (hq : q ≠ 0) : R ≤ finrank ℝ (Q (q:C.ker)).range := by
    change R ≤ finrank ℝ (continuousFormRows (kernelForm W C (q:C.ker))).range
    rw [continuousFormRows_rank]
    exact hrank q (fun hz => hq (Subtype.ext hz))
  let left := (fun p : H × X => read p.2 + (0 : RealChartSpace d)) ''
    {p : H × X | p.1 ≠ 0 ∧ Q (p.1:C.ker) p.2 = 0}
  let bad : Option I → Set (RealChartSpace d)
    | none => left
    | some i => β i '' Z' i
  have hnull (i : Option I) : volume (bad i) = 0 := by
    cases i with
    | none => exact earlier_left_radicals_readout_null Q H hR hleft read 0
    | some i =>
      exact avoidance_differentiable_image_null (E := RealChartSpace (m i)) (p := d)
        (by simpa using ((hcharts i).2.2.trans_lt hright)) (Z' i) (β i) (hβ i)
  obtain ⟨a,ha,havoid⟩ := Coefficients.Continuation.existsAvoidingCountableNull V
    (hVo.measure_pos volume ⟨g z₀,hzV⟩) bad hnull
  obtain ⟨z,hz,he⟩ := hVU ha
  refine ⟨z,hz,?_,?_⟩
  · apply Submodule.disjoint_def.mpr
    intro q hq hk
    by_contra hnq
    apply havoid none
    have hh : Q q (φ z) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      exact DFunLike.congr_fun (show kernelForm W C q (φ z) = 0 from hk) v
    exact ⟨(⟨q,hq⟩,φ z),⟨fun h => hnq (congrArg Subtype.val h),hh⟩,(add_zero _).trans he⟩
  · intro v hv
    by_contra hv0
    have hu : φ z ≠ 0 := fun h => one_ne_zero ((hn z hz).symm.trans (by rw [h,map_zero]))
    obtain ⟨i,w,hw,t,ht,he'⟩ := hcover (φ z) hu ⟨v,hv0,hv⟩
    have hel : ell (γ i w) = t := by rw [← he',map_smul,hn z hz,smul_eq_mul,mul_one]
    apply havoid (some i)
    refine ⟨w,⟨hw,hel.trans_ne ht⟩,?_⟩
    change read ((ell (γ i w))⁻¹ • γ i w) = a
    rw [hel,← he',smul_smul,inv_mul_cancel₀ ht,one_smul]
    exact he

structure MaterialTuplePoint (r : ℕ) (Y : Set X) where
  u : X
  mem : u ∈ Y
  right : Basis (Fin r) ℝ (rightAt W C u)
  left : Basis (Fin r) ℝ (leftAt W C u)

variable {W C}

def MaterialTuplePoint.leftStress {r : ℕ} {Y : Set X} (p : MaterialTuplePoint W C r Y) (i : Fin r) : C.ker :=
  p.left i

def MaterialTuplePoint.rightReading {r : ℕ} {Y : Set X} (p : MaterialTuplePoint W C r Y) (i : Fin r) :
    Module.Dual ℝ W := materialDirectionReading W p.u (p.right i)

variable (W C)

/-- A real constant-corank branch supplies any finite number of points
under the two strict span budgets. Every right vector comes from a basis
of its actual kernel; every stress is in the corresponding left kernel. -/
theorem exists_independent_projective_direction_tuple
    (hW : finrank ℝ W = 2*finrank ℝ X-1) (hsquare : finrank ℝ C.ker = finrank ℝ X)
    (hsym : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (J R : ℕ) (hsingle : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J)
    (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    {d r : ℕ} (U : Set (RealChartSpace d)) (hU : IsOpen U) (hne : U.Nonempty)
    (φ : RealChartSpace d → X) (hφ : ContDiffOn ℝ ∞ φ U) (hi : ∀ z ∈ U,Function.Injective (fderiv ℝ φ z))
    (ell : StrongDual ℝ X) (hn : ∀ z ∈ U,ell (φ z)=1) (hlevel : ∀ z ∈ U,finrank ℝ (rightAt W C (φ z))=r)
    (G : ℕ) (hleft : r*G+finrank ℝ X < d+R) (hright : r*G+J < d) :
    ∃ p : Fin G → MaterialTuplePoint W C r (φ '' U),
      LinearIndependent ℝ (fun z : Fin G × Fin r => (p z.1).leftStress z.2) ∧
      LinearIndependent ℝ (fun z : Fin G × Fin r => (p z.1).rightReading z.2) := by
  classical
  let P := MaterialTuplePoint W C r (φ '' U)
  have go : ∀ g ≤ G, ∃ p : Fin g → P,
      LinearIndependent ℝ (fun z : Fin g × Fin r => (p z.1).leftStress z.2) ∧
      LinearIndependent ℝ (fun z : Fin g × Fin r => (p z.1).rightReading z.2) := by
    intro g
    induction g with
    | zero =>
      intro _
      exact ⟨Fin.elim0,linearIndependent_empty_type ..,linearIndependent_empty_type ..⟩
    | succ g ih =>
      intro hg
      obtain ⟨old,hl,hr⟩ := ih (Nat.le_of_succ_le hg)
      let H := Submodule.span ℝ (range (fun z : Fin g × Fin r => (old z.1).leftStress z.2))
      let L := Submodule.span ℝ (range (fun z : Fin g × Fin r => (old z.1).rightReading z.2))
      have hH : finrank ℝ H = r*g := by simpa [H,Nat.mul_comm] using finrank_span_eq_card hl
      have hL : finrank ℝ L = r*g := by simpa [L,Nat.mul_comm] using finrank_span_eq_card hr
      have hrg := Nat.mul_le_mul_left r (Nat.le_of_succ_le hg)
      obtain ⟨z,hz,hdis,havoid⟩ := exists_projective_direction_independent_of_spans W C hW hsym J R
        hsingle hdouble hrank U hU hne φ hφ hi ell hn H L (by omega) (by omega)
      let br := Module.finBasisOfFinrankEq ℝ (rightAt W C (φ z)) (hlevel z hz)
      letI : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ
      letI : AddCommGroup (leftAt W C (φ z)) := Module.addCommMonoidToAddCommGroup ℝ
      let bl := Module.finBasisOfFinrankEq ℝ (leftAt W C (φ z))
        ((leftAt_finrank_eq_rightAt_of_square W C hsquare (φ z)).trans (hlevel z hz))
      let p : P := ⟨φ z,mem_image_of_mem φ hz,br,bl⟩
      let read := ((W.subtype.flip (φ z)).flip).comp (rightAt W C (φ z)).subtype
      have hker : (L.mkQ.comp read).ker = ⊥ := by
        apply (Submodule.eq_bot_iff _).mpr
        intro v hv
        apply Subtype.ext
        exact havoid v ((Submodule.Quotient.mk_eq_zero L).mp hv)
      have hnew : LinearIndependent ℝ (fun j => L.mkQ (p.rightReading j)) :=
        br.linearIndependent.map' (L.mkQ.comp read) hker
      exact ⟨Fin.cons p old,
        prepend_group (fun q : P => q.leftStress) p old hl (basis_independent_mod_disjoint bl hdis),
        prepend_group (fun q : P => q.rightReading) p old hr hnew⟩
  exact go G le_rfl

end CriticalEmbedding.SignedPencils.P03
