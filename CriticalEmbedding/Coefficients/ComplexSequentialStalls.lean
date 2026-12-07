import CriticalEmbedding.Coefficients.ComplexPencilNormals
import CriticalEmbedding.Coefficients.SequentialPencilStalls
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Complex causal normal rank on the original real scalar parameters

The actual prefix equations are lower triangular in the selected firsts.
Their diagonal maps are supplied by the regular/radical charts. The
resulting complex surjectivity is then restricted to real perturbations:
only its undoubled complex rank is retained. All real dimensions of the
material mark and normalized singular coefficients are paid in the
projection. Raw-dependent unselected jets are held fixed as ancillary
data, rather than added to the marked-source dimension.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.ComplexStall

open Set MeasureTheory Module Continuation
open scoped BigOperators ContDiff Classical

section TriangularLinearMap

variable {m : ℕ} {E F : Fin m → Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)]

/-- Surjective diagonal blocks and zero strictly upper blocks give a
surjective total linear map. The blocks may have different dimensions.
The last nonzero component of an annihilating functional would contradict
the surjectivity of that diagonal block. -/
theorem lowerTriangular_surjective (L : ((i : Fin m) → E i) →ₗ[ℂ] ((i : Fin m) → F i))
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

variable {m : ℕ} {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Exactly the ordinary firsts preceding the named stall. -/
def priorIndex (i : Fin m) : Fin i.val ↪ Fin m :=
  ⟨fun j => ⟨j.val, j.isLt.trans i.isLt⟩, by
    intro a b h
    exact Fin.ext (congrArg (fun z : Fin m => z.val) h)⟩

def priorFirsts (i : Fin m) : (Fin m → E) →L[ℂ] (Fin i.val → E) :=
  Pi.compRightL ℂ (fun _ : Fin m => E) (priorIndex i)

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
    ((Fin m → E) × X) →L[ℂ] (X × ((Fin i.val → E) × E)) :=
  (ContinuousLinearMap.snd ℂ (Fin m → E) X).prod
    (((priorFirsts i).comp (ContinuousLinearMap.fst ℂ (Fin m → E) X)).prod
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (Fin m → E) X)))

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

variable {F : Fin m → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]

def causalEquations (normal : (i : Fin m) → X × ((Fin i.val → E) × E) → F i)
    (z : (Fin m → E) × X) : (i : Fin m) → F i :=
  fun i => normal i (causalArgument i z)

theorem contDiff_causalEquations
    (normal : (i : Fin m) → X × ((Fin i.val → E) × E) → F i)
    (hsmooth : ∀ i, ContDiff ℂ ∞ (normal i)) : ContDiff ℂ ∞ (causalEquations normal) := by
  apply contDiff_pi.mpr
  intro i
  exact (hsmooth i).comp (causalArgument (X := X) (E := E) i).contDiff

def causalDerivative (normal : (i : Fin m) → X × ((Fin i.val → E) × E) → F i)
    (z : (Fin m → E) × X) : ((Fin m → E) × X) →L[ℂ] ((i : Fin m) → F i) :=
  ContinuousLinearMap.pi fun i =>
    (fderiv ℂ (normal i) (causalArgument i z)).comp (causalArgument i)

theorem hasFDerivAt_causalEquations
    (normal : (i : Fin m) → X × ((Fin i.val → E) × E) → F i)
    (z : (Fin m → E) × X)
    (hdiff : ∀ i, DifferentiableAt ℂ (normal i) (causalArgument i z)) :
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
    (hdiff : ∀ i, DifferentiableAt ℂ (normal i) (causalArgument i z))
    (hdiag : ∀ i, Function.Surjective
      (fun v : E => fderiv ℂ (normal i) (causalArgument i z) (0,(0,v)))) :
    Function.Surjective (fun v : Fin m → E => fderiv ℂ (causalEquations normal) z (v,0)) := by
  let L : (Fin m → E) →ₗ[ℂ] ((i : Fin m) → F i) :=
    ((causalDerivative normal z).comp
      (ContinuousLinearMap.inl ℂ (Fin m → E) X)).toLinearMap
  have hL : Function.Surjective L := by
    apply lowerTriangular_surjective L
    · intro i j hij v
      change fderiv ℂ (normal i) (causalArgument i z)
        (causalArgument i (Pi.single j v,0)) = 0
      rw [causalArgument_future i j hij, map_zero]
    · intro i
      convert hdiag i using 1
      funext v
      change fderiv ℂ (normal i) (causalArgument i z)
        (causalArgument i (Pi.single i v,0)) = _
      rw [causalArgument_current]
  rw [(hasFDerivAt_causalEquations normal z hdiff).fderiv]
  exact hL

end PrefixArguments


section RealBlockSlice

variable {m n : ℕ}

def realBlockSlice (m n : ℕ) : (Fin m → Fin n → ℝ) →L[ℝ] (Fin m → Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => (realCoefficientSlice n).comp (ContinuousLinearMap.proj i)

theorem realBlockSlice_basis (i : Fin m) (j : Fin n) :
    realBlockSlice m n (Pi.single i (Pi.single j (1 : ℝ))) = Pi.single i (Pi.single j (1 : ℂ)) := by
  funext a b
  by_cases hi : a = i
  · subst a
    by_cases hj : b = j
    · subst b
      simp [realBlockSlice, realCoefficientSlice]
    · simp [realBlockSlice, realCoefficientSlice, Pi.single_apply, hj, Ne.symm hj]
  · simp [realBlockSlice, realCoefficientSlice, Pi.single_apply, hi, Ne.symm hi]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [FiniteDimensional ℂ F]

theorem complexRange_eq_span_realBlocks (D : (Fin m → Fin n → ℂ) →L[ℂ] F) :
    LinearMap.range D.toLinearMap = Submodule.span ℂ
      (LinearMap.range ((D.restrictScalars ℝ).comp (realBlockSlice m n)).toLinearMap : Set F) := by
  let L := ((D.restrictScalars ℝ).comp (realBlockSlice m n)).toLinearMap
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    have hx : (∑ i : Fin m, ∑ j : Fin n, x i j • Pi.single i (Pi.single j (1 : ℂ))) = x := by
      funext a b
      have term (i : Fin m) (j : Fin n) :
          (x i j • (Pi.single i (Pi.single j (1 : ℂ)) : Fin m → Fin n → ℂ)) a b =
            (if i = a then (if j = b then x i j else 0) else 0) := by
        by_cases h : i = a
        · subst i
          by_cases g : j = b
          · subst j
            simp
          · simp [Pi.single_apply, g, Ne.symm g]
        · simp [Pi.single_apply, h, Ne.symm h]
      simp only [Finset.sum_apply]
      simp_rw [term]
      simp
    change D x ∈ Submodule.span ℂ (LinearMap.range L : Set F)
    rw [← hx, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨Pi.single i (Pi.single j (1 : ℝ)),?_⟩
    change D (realBlockSlice m n (Pi.single i (Pi.single j (1 : ℝ)))) = _
    rw [realBlockSlice_basis]
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact ⟨realBlockSlice m n v,rfl⟩

theorem complexNormalRank_le_realBlocks (D : (Fin m → Fin n → ℂ) →L[ℂ] F) :
    Module.finrank ℂ (LinearMap.range D.toLinearMap) ≤ Module.finrank ℝ
      (LinearMap.range ((D.restrictScalars ℝ).comp (realBlockSlice m n)).toLinearMap) := by
  rw [complexRange_eq_span_realBlocks]
  exact complexSpan_le_realRank _

end RealBlockSlice

section ActualRealRank

variable {p m n : ℕ} {X A : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]

/-- The complete complex causal rank is a lower bound for the real rank
of the same composed equations in the original scalar parameters. All
unselected jets and marks are fixed by the actual raw lifts. -/
theorem causal_realRaw_rank (r : Fin m → ℕ)
    (normal : (i : Fin m) → A × ((Fin i.val → Fin n → ℂ) × (Fin n → ℂ)) → Fin (r i) → ℂ)
    (hsmooth : ∀ i, ContDiff ℂ ∞ (normal i))
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (ancillary : (Fin p → ℝ) × X → A) (z : (Fin p → ℝ) × X)
    (hjet : DifferentiableAt ℝ jet z) (hanc : DifferentiableAt ℝ ancillary z)
    (hdiag : ∀ i, Function.Surjective (fun v : Fin n → ℂ =>
      fderiv ℂ (normal i) (causalArgument i (realBlockSlice m n (jet z),ancillary z)) (0,(0,v))))
    (hlift : ∀ v : Fin m → Fin n → ℝ, ∃ t : Fin p → ℝ,
      fderiv ℝ jet z (t,0) = v ∧ fderiv ℝ ancillary z (t,0) = 0) :
    (∑ i, r i) ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ
      (fun q => causalEquations normal (realBlockSlice m n (jet q),ancillary q)) z).toLinearMap) := by
  let F := (i : Fin m) → Fin (r i) → ℂ
  let Z := (Fin m → Fin n → ℂ) × A
  let zc : Z := (realBlockSlice m n (jet z),ancillary z)
  let G := causalEquations normal
  let D : (Fin m → Fin n → ℂ) →L[ℂ] F :=
    (fderiv ℂ G zc).comp (ContinuousLinearMap.inl ℂ (Fin m → Fin n → ℂ) A)
  have hG : DifferentiableAt ℂ G zc :=
    (contDiff_causalEquations normal hsmooth).differentiable (by simp) zc
  have hD : Function.Surjective D :=
    causalEquations_newFirsts_surjective normal zc
      (fun i => (hsmooth i).differentiable (by simp) _) hdiag
  have hdimD : Module.finrank ℂ (LinearMap.range D.toLinearMap) = ∑ i, r i := by
    rw [LinearMap.range_eq_top.mpr hD, finrank_top, Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun]
  let H := fun q : (Fin p → ℝ) × X => G (realBlockSlice m n (jet q),ancillary q)
  let L : (Fin m → Fin n → ℝ) →L[ℝ] F := (D.restrictScalars ℝ).comp (realBlockSlice m n)
  have hc := (hG.hasFDerivAt.restrictScalars ℝ).comp z
    (((realBlockSlice m n).hasFDerivAt.comp z hjet.hasFDerivAt).prodMk hanc.hasFDerivAt)
  have heq : fderiv ℝ H z = ((fderiv ℂ G zc).restrictScalars ℝ).comp
      (((realBlockSlice m n).comp (fderiv ℝ jet z)).prod (fderiv ℝ ancillary z)) := hc.fderiv
  have hle : LinearMap.range L.toLinearMap ≤ LinearMap.range (fderiv ℝ H z).toLinearMap := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨t,hv,ha⟩ := hlift v
    refine ⟨(t,0),?_⟩
    rw [heq]
    change fderiv ℂ G zc (realBlockSlice m n (fderiv ℝ jet z (t,0)),
      fderiv ℝ ancillary z (t,0)) = D (realBlockSlice m n v)
    rw [hv,ha]
    rfl
  exact hdimD.symm.le.trans ((complexNormalRank_le_realBlocks D).trans (Submodule.finrank_mono hle))

/-- A mixed complex normal family is removed in one real incidence
projection. There is no surjectivity premise for the joint derivative. -/
theorem causal_projection_null (r : Fin m → ℕ)
    (normal : (i : Fin m) → A × ((Fin i.val → Fin n → ℂ) × (Fin n → ℂ)) → Fin (r i) → ℂ)
    (hsmooth : ∀ i, ContDiff ℂ ∞ (normal i))
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (ancillary : (Fin p → ℝ) × X → A)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (hjet : ContDiffOn ℝ ∞ jet U) (hanc : ContDiffOn ℝ ∞ ancillary U)
    (R : Set ((Fin p → ℝ) × X))
    (hR : ∀ z ∈ R, z ∈ U ∧ causalEquations normal (realBlockSlice m n (jet z),ancillary z) = 0 ∧
      ∀ i, Function.Surjective (fun v : Fin n → ℂ => fderiv ℂ (normal i)
        (causalArgument i (realBlockSlice m n (jet z),ancillary z)) (0,(0,v))))
    (hlift : ∀ z ∈ R, ∀ v : Fin m → Fin n → ℝ, ∃ t : Fin p → ℝ,
      fderiv ℝ jet z (t,0) = v ∧ fderiv ℝ ancillary z (t,0) = 0)
    (hdim : Module.finrank ℝ X < ∑ i, r i) : volume (Prod.fst '' R) = 0 := by
  let H := fun z : (Fin p → ℝ) × X => causalEquations normal (realBlockSlice m n (jet z),ancillary z)
  have hH : ContDiffOn ℝ ∞ H U :=
    ((contDiff_causalEquations normal hsmooth).restrict_scalars ℝ).comp_contDiffOn
      (((realBlockSlice m n).contDiff.comp_contDiffOn hjet).prodMk hanc)
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume R Prod.fst
  intro z hz
  obtain ⟨hzU,hz0,hdiag⟩ := hR z hz
  have hrank := causal_realRaw_rank r normal hsmooth jet ancillary z
    ((hjet.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp))
    ((hanc.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)) hdiag (hlift z hz)
  have hbudget : Module.finrank ℝ ((Fin p → ℝ) × X) <
      p + Module.finrank ℝ (LinearMap.range (fderiv ℝ H z).toLinearMap) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
    exact Nat.add_lt_add_left (hdim.trans_le hrank) p
  obtain ⟨V,hV,hzV,_,hnull⟩ := GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
    hU hH contDiff_fst.contDiffOn hzU hz0 hbudget
  refine ⟨V,hV,hzV,measure_mono_null ?_ hnull⟩
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,⟨hw.2,(hR w hw.1).2.1⟩,rfl⟩

end ActualRealRank

section BranchNormals

variable {k n R d : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

def branchNormal (b : Branch k n R)
    (Q : A × (Fin d → Fin n → ℂ) → Fin k → ComplexRectBlock n n)
    (w : A → b.Witness) (z : A × ((Fin d → Fin n → ℂ) × (Fin n → ℂ))) : Fin b.rows → ℂ :=
  b.equation (Q (z.1,z.2.1)) (w z.1) z.2.2

theorem contDiff_branchNormal (b : Branch k n R)
    (Q : A × (Fin d → Fin n → ℂ) → Fin k → ComplexRectBlock n n)
    (w : A → b.Witness) (hQ : ContDiff ℂ ∞ Q) (hw : ContDiff ℂ ∞ w) :
    ContDiff ℂ ∞ (branchNormal b Q w) := by
  have hp : ContDiff ℂ ∞ (fun z : A × ((Fin d → Fin n → ℂ) × (Fin n → ℂ)) => (z.1,z.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  exact b.contDiff_equation.comp ((hQ.comp hp).prodMk
    ((hw.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd)))

/-- The prefix and the normalization are frozen by the diagonal first
variation; its derivative is the actual single-branch derivative. -/
theorem branchNormal_ownFirst (b : Branch k n R)
    (Q : A × (Fin d → Fin n → ℂ) → Fin k → ComplexRectBlock n n)
    (w : A → b.Witness) (hQ : ContDiff ℂ ∞ Q) (hw : ContDiff ℂ ∞ w)
    (z : A × ((Fin d → Fin n → ℂ) × (Fin n → ℂ)))
    (hreg : b.RegularAt (Q (z.1,z.2.1)) (w z.1) z.2.2) :
    Function.Surjective (fun v : Fin n → ℂ => fderiv ℂ (branchNormal b Q w) z (0,(0,v))) := by
  let enter : (Fin n → ℂ) →L[ℂ] (A × ((Fin d → Fin n → ℂ) × (Fin n → ℂ))) :=
    (0 : (Fin n → ℂ) →L[ℂ] A).prod
      ((0 : (Fin n → ℂ) →L[ℂ] (Fin d → Fin n → ℂ)).prod (ContinuousLinearMap.id ℂ _))
  have he : HasFDerivAt (fun v : Fin n → ℂ => (z.1,(z.2.1,v))) enter z.2.2 :=
    (hasFDerivAt_const z.1 z.2.2).prodMk
      ((hasFDerivAt_const z.2.1 z.2.2).prodMk (hasFDerivAt_id z.2.2))
  have hc := (((contDiff_branchNormal b Q w hQ hw).differentiable (by simp) z).hasFDerivAt.comp z.2.2 he).fderiv
  have heq : fderiv ℂ (b.equation (Q (z.1,z.2.1)) (w z.1)) z.2.2 =
      (fderiv ℂ (branchNormal b Q w) z).comp enter := hc
  intro y
  obtain ⟨v,hv⟩ := b.ownFirst_surjective (Q (z.1,z.2.1)) (w z.1) z.2.2 hreg y
  exact ⟨v,(DFunLike.congr_fun heq v).symm.trans hv⟩

end BranchNormals

/-- All genuine branch regularity conditions now produce the complex
normal ranks internally, and the same real raw lifts pay their joint
real rank. Only the original marked host is charged. -/
theorem selectedBranches_projection_null {p m n k R : ℕ} {X A : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
    (b : Fin m → Branch k n R)
    (Q : (i : Fin m) → A × (Fin i.val → Fin n → ℂ) → Fin k → ComplexRectBlock n n)
    (w : (i : Fin m) → A → (b i).Witness)
    (hQ : ∀ i, ContDiff ℂ ∞ (Q i)) (hw : ∀ i, ContDiff ℂ ∞ (w i))
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (ancillary : (Fin p → ℝ) × X → A)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (hjet : ContDiffOn ℝ ∞ jet U) (hanc : ContDiffOn ℝ ∞ ancillary U)
    (S : Set ((Fin p → ℝ) × X))
    (hS : ∀ z ∈ S, z ∈ U ∧
      causalEquations (fun i => branchNormal (b i) (Q i) (w i)) (realBlockSlice m n (jet z),ancillary z) = 0 ∧
      ∀ i, (b i).RegularAt (Q i (ancillary z,priorFirsts i (realBlockSlice m n (jet z))))
        (w i (ancillary z)) (realBlockSlice m n (jet z) i))
    (hlift : ∀ z ∈ S, ∀ v : Fin m → Fin n → ℝ, ∃ t : Fin p → ℝ,
      fderiv ℝ jet z (t,0) = v ∧ fderiv ℝ ancillary z (t,0) = 0)
    (hdim : Module.finrank ℝ X < ∑ i, (b i).rows) : volume (Prod.fst '' S) = 0 := by
  apply causal_projection_null (fun i => (b i).rows)
    (fun i => branchNormal (b i) (Q i) (w i))
    (fun i => contDiff_branchNormal (b i) (Q i) (w i) (hQ i) (hw i))
    jet ancillary U hU hjet hanc S ?_ hlift hdim
  intro z hz
  obtain ⟨hzU,hz0,hreg⟩ := hS z hz
  exact ⟨hzU,hz0,fun i => branchNormal_ownFirst (b i) (Q i) (w i) (hQ i) (hw i) _ (hreg i)⟩

/-- The finite singular choices spend both real coordinates of every
complex coefficient. The net rank per selected stall remains at least k. -/
theorem selectedBranches_real_dimension {m k n R d : ℕ} (b : Fin m → Branch k n R)
    (hR : k + 2*(k-1) ≤ R) (hd : d < m*k) :
    d + Module.finrank ℝ ((i : Fin m) → (b i).Witness) < ∑ i, (b i).rows := by
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (b i).row_budget hR)
  have heq : (∑ i : Fin m, (k + Module.finrank ℝ (b i).Witness)) =
      m*k + Module.finrank ℝ ((i : Fin m) → (b i).Witness) := by
    rw [Finset.sum_add_distrib, Module.finrank_pi_fintype]
    simp
  rw [heq] at hsum
  exact (Nat.add_lt_add_right hd _).trans_le hsum

#print axioms causal_realRaw_rank
#print axioms selectedBranches_projection_null
#print axioms selectedBranches_real_dimension

end CriticalEmbedding.Coefficients.ComplexStall
