import CriticalEmbedding.Coefficients.PencilStallStrata
import CriticalEmbedding.Coefficients.HeldInertia
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Data.Finset.Max

/-!
# Combining successive actual pencil normal equations

A prefix equation depends only on earlier ordinary firsts and its own new
first. Hence later input blocks have zero derivative in earlier equations.
The diagonal derivatives provided by the regular and radical stall charts
therefore give a surjective joint derivative. The proof below establishes
that fact for the actual causal map, then eliminates all selected stalls in
one projection. Projective radical coordinates are charged once per
singular stall. This provides the smooth real incidence step; the global
prefix cover and the complex algebraic real-locus step remain separate.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set MeasureTheory Module Continuation
open scoped BigOperators ContDiff Classical

section TriangularLinearMap

variable {m : ℕ} {E F : Fin m → Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
  [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]

/-- Surjective diagonal blocks and zero strictly upper blocks give a
surjective total linear map. The blocks may have different dimensions.
The last nonzero component of an annihilating functional would contradict
the surjectivity of that diagonal block. -/
theorem lowerTriangular_surjective (L : ((i : Fin m) → E i) →ₗ[ℝ] ((i : Fin m) → F i))
    (hupper : ∀ i j, i < j → ∀ v : E j, L (Pi.single j v) i = 0)
    (hdiag : ∀ i, Function.Surjective (fun v : E i => L (Pi.single i v) i)) :
    Function.Surjective L := by
  by_contra hnot
  have hr : LinearMap.range L < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    exact fun h => hnot (LinearMap.range_eq_top.mp h)
  obtain ⟨f, hf, hkill⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hr inferInstance
  have hsum (y : (i : Fin m) → F i) : f y = ∑ i, f (Pi.single i (y i)) := by
    calc
      f y = f (∑ i, Pi.single i (y i)) := congrArg f (LinearMap.sum_single_apply F y).symm
      _ = _ := map_sum f _ _
  let active : Finset (Fin m) := Finset.univ.filter fun i => ∃ v : F i, f (Pi.single i v) ≠ 0
  have hactive : active.Nonempty := by
    by_contra hn
    have hz : ∀ i, ∀ v : F i, f (Pi.single i v) = 0 := by
      intro i v
      by_contra hv
      exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨v,hv⟩⟩⟩
    apply hf
    apply LinearMap.ext
    intro y
    change f y = 0
    rw [hsum y]
    exact Finset.sum_eq_zero fun i _ => hz i (y i)
  let j := active.max' hactive
  have hj : j ∈ active := active.max'_mem hactive
  obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hj).2
  obtain ⟨v, hv⟩ := hdiag j y
  change L (Pi.single j v) j = y at hv
  have hother : ∀ i ∈ Finset.univ, i ≠ j → f (Pi.single i (L (Pi.single j v) i)) = 0 := by
    intro i _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [hupper i j hlt v, Pi.single_zero, map_zero]
    · by_contra hne
      have hi : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_,hne⟩⟩
      exact hgt.not_ge (active.le_max' i hi)
  have hnonzero : f (L (Pi.single j v)) ≠ 0 := by
    rw [hsum, Finset.sum_eq_single j hother (by simp), hv]
    exact hy
  apply hnonzero
  have hm : f (L (Pi.single j v)) ∈ (LinearMap.range L).map f :=
    Submodule.mem_map.mpr ⟨L (Pi.single j v), ⟨Pi.single j v,rfl⟩,rfl⟩
  rwa [hkill, Submodule.mem_bot] at hm

end TriangularLinearMap

section PrefixArguments

variable {m : ℕ} {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exactly the ordinary firsts preceding the named stall. -/
def priorIndex (i : Fin m) : Fin i.val ↪ Fin m :=
  ⟨fun j => ⟨j.val, j.isLt.trans i.isLt⟩, by
    intro a b h
    exact Fin.ext (congrArg (fun z : Fin m => z.val) h)⟩

def priorFirsts (i : Fin m) : (Fin m → E) →L[ℝ] (Fin i.val → E) :=
  Pi.compRightL ℝ (fun _ : Fin m => E) (priorIndex i)

theorem priorFirsts_single (i j : Fin m) (hij : i ≤ j) (v : E) :
    priorFirsts i (Pi.single j v) = 0 := by
  funext a
  have hne : priorIndex i a ≠ j := by
    intro h
    have heq := congrArg Fin.val h
    have hle : i.val ≤ j.val := hij
    have hlt := a.isLt
    change a.val = j.val at heq
    omega
  change (Pi.single j v : Fin m → E) (priorIndex i a) = 0
  simp [Pi.single_apply, hne, Ne.symm hne]

/-- The actual arguments of a prefix equation: the common witness/mark,
the preceding firsts, and its own newly appended first. -/
def causalArgument (i : Fin m) :
    ((Fin m → E) × X) →L[ℝ] (X × ((Fin i.val → E) × E)) :=
  (ContinuousLinearMap.snd ℝ (Fin m → E) X).prod
    (((priorFirsts i).comp (ContinuousLinearMap.fst ℝ (Fin m → E) X)).prod
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin m → E) X)))

theorem causalArgument_future (i j : Fin m) (hij : i < j) (v : E) :
    causalArgument (X := X) i (Pi.single j v,0) = 0 := by
  change ((0 : X), priorFirsts (E := E) i (Pi.single j v), (Pi.single j v : Fin m → E) i) = 0
  rw [priorFirsts_single i j hij.le]
  simp [Pi.single_apply, ne_of_lt hij, ne_of_gt hij]

theorem causalArgument_current (i : Fin m) (v : E) :
    causalArgument (X := X) i (Pi.single i v,0) = (0,(0,v)) := by
  change ((0 : X), priorFirsts (E := E) i (Pi.single i v), (Pi.single i v : Fin m → E) i) =
    ((0 : X),(0 : Fin i.val → E),v)
  rw [priorFirsts_single i i le_rfl]
  simp

variable {F : Fin m → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

def causalEquations (normal : (i : Fin m) → X × ((Fin i.val → E) × E) → F i)
    (z : (Fin m → E) × X) : (i : Fin m) → F i :=
  fun i => normal i (causalArgument i z)

theorem contDiff_causalEquations
    (normal : (i : Fin m) → X × ((Fin i.val → E) × E) → F i)
    (hsmooth : ∀ i, ContDiff ℝ ∞ (normal i)) : ContDiff ℝ ∞ (causalEquations normal) := by
  apply contDiff_pi.mpr
  intro i
  exact (hsmooth i).comp (causalArgument (X := X) (E := E) i).contDiff

def causalDerivative (normal : (i : Fin m) → X × ((Fin i.val → E) × E) → F i)
    (z : (Fin m → E) × X) : ((Fin m → E) × X) →L[ℝ] ((i : Fin m) → F i) :=
  ContinuousLinearMap.pi fun i =>
    (fderiv ℝ (normal i) (causalArgument i z)).comp (causalArgument i)

theorem hasFDerivAt_causalEquations
    (normal : (i : Fin m) → X × ((Fin i.val → E) × E) → F i)
    (z : (Fin m → E) × X)
    (hdiff : ∀ i, DifferentiableAt ℝ (normal i) (causalArgument i z)) :
    HasFDerivAt (causalEquations normal) (causalDerivative normal z) z := by
  apply hasFDerivAt_pi.mpr
  intro i
  exact (hdiff i).hasFDerivAt.comp z (causalArgument (X := X) (E := E) i).hasFDerivAt

/-- Each diagonal block is the genuine new-first derivative of that
stall's selected normal equations. The full prefix derivative is obtained
without assuming a surjective derivative for the simultaneous system. -/
theorem causalEquations_newFirsts_surjective
    (normal : (i : Fin m) → X × ((Fin i.val → E) × E) → F i)
    (z : (Fin m → E) × X)
    (hdiff : ∀ i, DifferentiableAt ℝ (normal i) (causalArgument i z))
    (hdiag : ∀ i, Function.Surjective
      (fun v : E => fderiv ℝ (normal i) (causalArgument i z) (0,(0,v)))) :
    Function.Surjective (fun v : Fin m → E => fderiv ℝ (causalEquations normal) z (v,0)) := by
  let L : (Fin m → E) →ₗ[ℝ] ((i : Fin m) → F i) :=
    ((causalDerivative normal z).comp
      (ContinuousLinearMap.inl ℝ (Fin m → E) X)).toLinearMap
  have hL : Function.Surjective L := by
    apply lowerTriangular_surjective L
    · intro i j hij v
      change fderiv ℝ (normal i) (causalArgument i z)
        (causalArgument i (Pi.single j v,0)) = 0
      rw [causalArgument_future i j hij, map_zero]
    · intro i
      convert hdiag i using 1
      funext v
      change fderiv ℝ (normal i) (causalArgument i z)
        (causalArgument i (Pi.single i v,0)) = _
      rw [causalArgument_current]
  rw [(hasFDerivAt_causalEquations normal z hdiff).fderiv]
  exact hL

end PrefixArguments

section SimultaneousProjection

variable {p m : ℕ} {E X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- All selected real stalls are removed in one incidence projection.
The raw jet map is the same map for all positions; every prefix equation
receives only the earlier entries of that one jet tuple. -/
theorem sequentialStall_projection_null (r : Fin m → ℕ)
    (normal : (i : Fin m) → X × ((Fin i.val → E) × E) → Fin (r i) → ℝ)
    (hsmooth : ∀ i, ContDiff ℝ ∞ (normal i))
    (jet : (Fin p → ℝ) × X → Fin m → E)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U) (hjet : ContDiffOn ℝ ∞ jet U)
    (R : Set ((Fin p → ℝ) × X))
    (hrelevant : ∀ z ∈ R, z ∈ U ∧ causalEquations normal (jet z,z.2) = 0 ∧
      ∀ i, Function.Surjective (fun v : E =>
        fderiv ℝ (normal i) (causalArgument i (jet z,z.2)) (0,(0,v))))
    (hsub : ∀ z ∈ R, Function.Surjective (fderiv ℝ (fun t => jet (t,z.2)) z.1))
    (hdim : Module.finrank ℝ X < ∑ i, r i) : volume (Prod.fst '' R) = 0 := by
  let F := fun z : (Fin p → ℝ) × X => causalEquations normal (jet z,z.2)
  have hF : ContDiffOn ℝ ∞ F U :=
    (contDiff_causalEquations normal hsmooth).comp_contDiffOn (hjet.prodMk contDiff_snd.contDiffOn)
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume R Prod.fst
  intro z hz
  obtain ⟨hzU,hzero,hdiag⟩ := hrelevant z hz
  have hj := (hjet.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have hn := (contDiff_causalEquations normal hsmooth).differentiable (by simp) (jet z,z.2)
  have hc := (hn.hasFDerivAt.comp z (hj.hasFDerivAt.prodMk hasFDerivAt_snd)).fderiv
  have hslice := (hj.hasFDerivAt.comp z.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv
  have hsur : Function.Surjective (fderiv ℝ F z) := by
    intro y
    obtain ⟨w,hw⟩ := causalEquations_newFirsts_surjective normal (jet z,z.2)
      (fun i => (hsmooth i).differentiable (by simp) _) hdiag y
    obtain ⟨v,hv⟩ := hsub z hz w
    have hjetv : fderiv ℝ jet z (v,0) = w :=
      (DFunLike.congr_fun hslice v).symm.trans hv
    refine ⟨(v,0),?_⟩
    change fderiv ℝ F z = _ at hc
    rw [hc]
    change fderiv ℝ (causalEquations normal) (jet z,z.2)
      (fderiv ℝ jet z (v,0),0) = y
    rw [hjetv]
    exact hw
  have hrank : Module.finrank ℝ (LinearMap.range (fderiv ℝ F z).toLinearMap) = ∑ i, r i := by
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun]
  have hbudget : Module.finrank ℝ ((Fin p → ℝ) × X) <
      p + Module.finrank ℝ (LinearMap.range (fderiv ℝ F z).toLinearMap) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, hrank]
    exact Nat.add_lt_add_left hdim p
  obtain ⟨V,hV,hzV,_,hnull⟩ :=
    GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
      hU hF contDiff_fst.contDiffOn hzU hzero hbudget
  refine ⟨V,hV,hzV,measure_mono_null ?_ hnull⟩
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,⟨hw.2,(hrelevant w hw.1).2.1⟩,rfl⟩

end SimultaneousProjection

section FixedAncillaryProjection

variable {p m : ℕ} {E X A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Unselected firsts and all protected data may vary with the raw
parameter. They are ancillary data, not additional marked coordinates.
The independent selected-first lift preserves their derivative, so no
spurious dimension charge is made for the unselected scalar inventory. -/
theorem sequentialStall_projection_null_of_fixed_ancillary (r : Fin m → ℕ)
    (normal : (i : Fin m) → A × ((Fin i.val → E) × E) → Fin (r i) → ℝ)
    (hsmooth : ∀ i, ContDiff ℝ ∞ (normal i))
    (jet : (Fin p → ℝ) × X → Fin m → E) (ancillary : (Fin p → ℝ) × X → A)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (hjet : ContDiffOn ℝ ∞ jet U) (hancillary : ContDiffOn ℝ ∞ ancillary U)
    (R : Set ((Fin p → ℝ) × X))
    (hrelevant : ∀ z ∈ R, z ∈ U ∧ causalEquations normal (jet z,ancillary z) = 0 ∧
      ∀ i, Function.Surjective (fun v : E =>
        fderiv ℝ (normal i) (causalArgument i (jet z,ancillary z)) (0,(0,v))))
    (hlift : ∀ z ∈ R, ∀ v : Fin m → E, ∃ t : Fin p → ℝ,
      fderiv ℝ jet z (t,0) = v ∧ fderiv ℝ ancillary z (t,0) = 0)
    (hdim : Module.finrank ℝ X < ∑ i, r i) : volume (Prod.fst '' R) = 0 := by
  let F := fun z : (Fin p → ℝ) × X => causalEquations normal (jet z,ancillary z)
  have hF : ContDiffOn ℝ ∞ F U :=
    (contDiff_causalEquations normal hsmooth).comp_contDiffOn (hjet.prodMk hancillary)
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume R Prod.fst
  intro z hz
  obtain ⟨hzU,hzero,hdiag⟩ := hrelevant z hz
  have hj := (hjet.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have ha := (hancillary.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have hn := (contDiff_causalEquations normal hsmooth).differentiable (by simp) (jet z,ancillary z)
  have hc := (hn.hasFDerivAt.comp z (hj.hasFDerivAt.prodMk ha.hasFDerivAt)).fderiv
  have hsur : Function.Surjective (fderiv ℝ F z) := by
    intro y
    obtain ⟨w,hw⟩ := causalEquations_newFirsts_surjective normal (jet z,ancillary z)
      (fun i => (hsmooth i).differentiable (by simp) _) hdiag y
    obtain ⟨v,hvj,hva⟩ := hlift z hz w
    refine ⟨(v,0),?_⟩
    change fderiv ℝ F z = _ at hc
    rw [hc]
    change fderiv ℝ (causalEquations normal) (jet z,ancillary z)
      (fderiv ℝ jet z (v,0),fderiv ℝ ancillary z (v,0)) = y
    rw [hvj,hva]
    exact hw
  have hrank : Module.finrank ℝ (LinearMap.range (fderiv ℝ F z).toLinearMap) = ∑ i, r i := by
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun]
  have hbudget : Module.finrank ℝ ((Fin p → ℝ) × X) <
      p + Module.finrank ℝ (LinearMap.range (fderiv ℝ F z).toLinearMap) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, hrank]
    exact Nat.add_lt_add_left hdim p
  obtain ⟨V,hV,hzV,_,hnull⟩ :=
    GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
      hU hF contDiff_fst.contDiffOn hzU hzero hbudget
  refine ⟨V,hV,hzV,measure_mono_null ?_ hnull⟩
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,⟨hw.2,(hrelevant w hw.1).2.1⟩,rfl⟩

end FixedAncillaryProjection

/-! ## Actual regular and radical branch equations -/

/-- The two normal equations supplied by the preceding pencil split.
Every coefficient field is a function of the mark and the strict prefix. -/
inductive PrefixStallNormal (X : Type*) (n d r : ℕ) where
  | squares (forms : X × (Fin d → Fin n → ℝ) → Fin r → OrdinaryBilinearForm (Fin n → ℝ))
  | radical (rows cols : Fin r ↪ Fin n) (matrix : X × (Fin d → Fin n → ℝ) → RectBlock n n)

namespace PrefixStallNormal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n d r : ℕ}

def equation (B : PrefixStallNormal X n d r)
    (z : X × ((Fin d → Fin n → ℝ) × (Fin n → ℝ))) : Fin r → ℝ :=
  match B with
  | .squares Q => pencilSquares (Q (z.1,z.2.1)) z.2.2
  | .radical rows _ D => selectedRadicalRows rows (D (z.1,z.2.1)) z.2.2

def IsSmooth (B : PrefixStallNormal X n d r) : Prop :=
  match B with
  | .squares Q => ContDiff ℝ ∞ Q
  | .radical _ _ D => ContDiff ℝ ∞ D

/-- The regularity certificate is a true pencil-gradient test or a true
nonzero radical minor; it is not a joint normal-rank premise. -/
def RegularAt (B : PrefixStallNormal X n d r)
    (z : X × ((Fin d → Fin n → ℝ) × (Fin n → ℝ))) : Prop :=
  match B with
  | .squares Q => Function.Surjective (pencilSquareDerivative (Q (z.1,z.2.1)) z.2.2)
  | .radical rows cols D => ((Matrix.of (D (z.1,z.2.1))).submatrix rows cols).det ≠ 0

set_option backward.isDefEq.respectTransparency false in
theorem contDiff_equation (B : PrefixStallNormal X n d r) (hB : B.IsSmooth) :
    ContDiff ℝ ∞ B.equation := by
  cases B with
  | squares Q =>
      have hp : ContDiff ℝ ∞ (fun z : X × ((Fin d → Fin n → ℝ) × (Fin n → ℝ)) =>
          (z.1,z.2.1)) := by fun_prop
      have hc : ContDiff ℝ ∞ (fun z : X × ((Fin d → Fin n → ℝ) × (Fin n → ℝ)) =>
          z.2.2) := by fun_prop
      change ContDiff ℝ ∞ Q at hB
      exact (contDiff_jointPencilSquares (E := Fin n → ℝ) (k := r)).comp ((hB.comp hp).prodMk hc)
  | radical rows cols D =>
      have hp : ContDiff ℝ ∞ (fun z : X × ((Fin d → Fin n → ℝ) × (Fin n → ℝ)) =>
          (z.1,z.2.1)) := by fun_prop
      have hc : ContDiff ℝ ∞ (fun z : X × ((Fin d → Fin n → ℝ) × (Fin n → ℝ)) =>
          z.2.2) := by fun_prop
      change ContDiff ℝ ∞ D at hB
      exact (contDiff_jointSelectedRadicalRows rows).comp ((hB.comp hp).prodMk hc)

/-- All previous firsts and the witness stay fixed in the diagonal
variation, so the actual branch calculation supplies the full target. -/
theorem ownFirst_surjective (B : PrefixStallNormal X n d r) (hB : B.IsSmooth)
    (z : X × ((Fin d → Fin n → ℝ) × (Fin n → ℝ))) (hreg : B.RegularAt z) :
    Function.Surjective (fun v : Fin n → ℝ => fderiv ℝ B.equation z (0,(0,v))) := by
  let A := X × ((Fin d → Fin n → ℝ) × (Fin n → ℝ))
  let enter : (Fin n → ℝ) →L[ℝ] A :=
    (0 : (Fin n → ℝ) →L[ℝ] X).prod
      ((0 : (Fin n → ℝ) →L[ℝ] (Fin d → Fin n → ℝ)).prod
        (ContinuousLinearMap.id ℝ (Fin n → ℝ)))
  have he : HasFDerivAt (fun v : Fin n → ℝ => (z.1,(z.2.1,v))) enter z.2.2 :=
    (hasFDerivAt_const z.1 z.2.2).prodMk
      ((hasFDerivAt_const z.2.1 z.2.2).prodMk (hasFDerivAt_id z.2.2))
  have hd := ((B.contDiff_equation hB).differentiable (by simp) z).hasFDerivAt
  have hc := (hd.comp z.2.2 he).fderiv
  cases B with
  | squares Q =>
      change fderiv ℝ (pencilSquares (Q (z.1,z.2.1))) z.2.2 = _ at hc
      rw [(hasFDerivAt_pencilSquares (E := Fin n → ℝ) (Q (z.1,z.2.1)) z.2.2).fderiv] at hc
      change Function.Surjective (pencilSquareDerivative (Q (z.1,z.2.1)) z.2.2) at hreg
      intro y
      obtain ⟨v,hv⟩ := hreg y
      refine ⟨v,?_⟩
      exact (DFunLike.congr_fun hc v).symm.trans hv
  | radical rows cols D =>
      change fderiv ℝ (selectedRadicalRows rows (D (z.1,z.2.1))) z.2.2 = _ at hc
      rw [(selectedRadicalRows rows (D (z.1,z.2.1))).hasFDerivAt.fderiv] at hc
      intro y
      obtain ⟨v,hv⟩ := selectedRadicalRows_surjective rows cols (D (z.1,z.2.1)) hreg y
      refine ⟨v,?_⟩
      exact (DFunLike.congr_fun hc v).symm.trans hv

end PrefixStallNormal

/-- A mixed family of real regular/radical pencil branches now discharges
all diagonal derivative obligations internally. The same raw first tuple
is used at every selected position and through every prefix. -/
theorem selectedPencilStalls_projection_null {p m n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (r : Fin m → ℕ) (branch : (i : Fin m) → PrefixStallNormal X n i.val (r i))
    (hsmooth : ∀ i, (branch i).IsSmooth)
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U) (hjet : ContDiffOn ℝ ∞ jet U)
    (R : Set ((Fin p → ℝ) × X))
    (hrelevant : ∀ z ∈ R, z ∈ U ∧
      causalEquations (fun i => (branch i).equation) (jet z,z.2) = 0 ∧
      ∀ i, (branch i).RegularAt (causalArgument i (jet z,z.2)))
    (hsub : ∀ z ∈ R, Function.Surjective (fderiv ℝ (fun t => jet (t,z.2)) z.1))
    (hdim : Module.finrank ℝ X < ∑ i, r i) : volume (Prod.fst '' R) = 0 := by
  apply sequentialStall_projection_null r (fun i => (branch i).equation)
    (fun i => (branch i).contDiff_equation (hsmooth i)) jet U hU hjet R ?_ hsub hdim
  intro z hz
  obtain ⟨hzU,hzero,hreg⟩ := hrelevant z hz
  exact ⟨hzU,hzero,fun i => (branch i).ownFirst_surjective (hsmooth i) _ (hreg i)⟩

/-- The actual mixed prefix charts with raw-dependent ancillary data.
Only the genuine material/witness host X appears in the dimension bill. -/
theorem selectedPencilStalls_projection_null_of_fixed_ancillary {p m n : ℕ} {X A : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (r : Fin m → ℕ) (branch : (i : Fin m) → PrefixStallNormal A n i.val (r i))
    (hsmooth : ∀ i, (branch i).IsSmooth)
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ) (ancillary : (Fin p → ℝ) × X → A)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (hjet : ContDiffOn ℝ ∞ jet U) (hancillary : ContDiffOn ℝ ∞ ancillary U)
    (R : Set ((Fin p → ℝ) × X))
    (hrelevant : ∀ z ∈ R, z ∈ U ∧
      causalEquations (fun i => (branch i).equation) (jet z,ancillary z) = 0 ∧
      ∀ i, (branch i).RegularAt (causalArgument i (jet z,ancillary z)))
    (hlift : ∀ z ∈ R, ∀ v : Fin m → Fin n → ℝ, ∃ t : Fin p → ℝ,
      fderiv ℝ jet z (t,0) = v ∧ fderiv ℝ ancillary z (t,0) = 0)
    (hdim : Module.finrank ℝ X < ∑ i, r i) : volume (Prod.fst '' R) = 0 := by
  apply sequentialStall_projection_null_of_fixed_ancillary r (fun i => (branch i).equation)
    (fun i => (branch i).contDiff_equation (hsmooth i)) jet ancillary U hU hjet hancillary R
    ?_ hlift hdim
  intro z hz
  obtain ⟨hzU,hzero,hreg⟩ := hrelevant z hz
  exact ⟨hzU,hzero,fun i => (branch i).ownFirst_surjective (hsmooth i) _ (hreg i)⟩

/-- A singular branch pays its projective coefficient coordinates once;
the remaining fee is still at least k for every selected stall. -/
theorem sequentialStall_rankBill {m k : ℕ} (r : Fin m → ℕ) (singular : Finset (Fin m))
    (hreg : ∀ i, i ∉ singular → k ≤ r i)
    (hsing : ∀ i ∈ singular, k+(k-1) ≤ r i) :
    m*k + singular.card*(k-1) ≤ ∑ i, r i := by
  have hpoint (i : Fin m) : k + (if i ∈ singular then k-1 else 0) ≤ r i := by
    by_cases hi : i ∈ singular
    · simpa only [if_pos hi] using hsing i hi
    · simpa only [if_neg hi, add_zero] using hreg i hi
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  have hs : (∑ i : Fin m, if i ∈ singular then k-1 else 0) = singular.card*(k-1) := by
    simp
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, hs] using hsum

theorem sequentialStall_dimensionBill {m k d : ℕ} (r : Fin m → ℕ) (singular : Finset (Fin m))
    (hreg : ∀ i, i ∉ singular → k ≤ r i)
    (hsing : ∀ i ∈ singular, k+(k-1) ≤ r i) (hd : d < m*k) :
    d + singular.card*(k-1) < ∑ i, r i := by
  exact (Nat.add_lt_add_right hd _).trans_le (sequentialStall_rankBill r singular hreg hsing)

/-- The eight-square-root-many fee pays for the full moving-plane and
marked-source charge on an absolute tail. The parameter S may be the
actual ceiling of sqrt(n), including perfect-square dimensions. -/
theorem absoluteEightStallFee (C : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : ℕ, n ≤ S^2 → S ≤ Nat.sqrt n + 1 →
      3*n + n/20 + C*S < (8*S)*(S/2) := by
  obtain ⟨n₁,h₁⟩ := inertiaSquareRootReserve (C+4)
  refine ⟨max 100 n₁,?_⟩
  intro n hn S hs hS
  have hn100 : 100 ≤ n := (le_max_left _ _).trans hn
  have hn₁ : n₁ ≤ n := (le_max_right _ _).trans hn
  have hsmall := h₁ n hn₁ ((C+4)*S) (Nat.mul_le_mul_left (C+4) hS)
  have hround : S ≤ 2*(S/2)+1 := by omega
  have hround' := Nat.mul_le_mul_left (4*S) hround
  have hdiv := Nat.mul_div_le n 20
  nlinarith

end CriticalEmbedding.Coefficients
