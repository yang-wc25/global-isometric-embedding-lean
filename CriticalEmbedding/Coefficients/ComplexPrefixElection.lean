import CriticalEmbedding.Coefficients.ComplexSequentialStalls
import CriticalEmbedding.Coefficients.PhysicalPrefixStalls

/-!
# Finite prefix patterns with all complex witness coordinates paid

Each finite choice of selected ordinary positions, actual prefix pivot
charts and regular/radical branches has a null projection in the original
real scalar parameters. The normalized singular coefficients are genuine
marked coordinates. Unselected earlier scalar firsts remain raw-dependent
ancillary data. This construction never elects a complex raw parameter.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.ComplexStall

open Set MeasureTheory Module Continuation ComplexPrefix
open scoped BigOperators Classical ContDiff

section Readers

variable {m b n : ℕ}

def selectedRead (u : Fin b ↪o Fin m) :
    (Fin m → Fin n → ℝ) →L[ℝ] (Fin b → Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (u i)

def unselectedRead (u : Fin b ↪o Fin m) :
    (Fin m → Fin n → ℝ) →L[ℝ] (PhysicalPrefix.Unselected u → Fin n → ℂ) :=
  ContinuousLinearMap.pi fun j => (realCoefficientSlice n).comp (ContinuousLinearMap.proj j.val)

theorem selectedRead_put (u : Fin b ↪o Fin m) (v : Fin b → Fin n → ℝ) :
    selectedRead u (PhysicalPrefix.putSelected u v) = v := by
  exact congrArg Prod.snd (PhysicalPrefix.split_putSelected (F := ℝ) u v)

theorem unselectedRead_put (u : Fin b ↪o Fin m) (v : Fin b → Fin n → ℝ) :
    unselectedRead u (PhysicalPrefix.putSelected u v) = 0 := by
  have h := congrArg Prod.fst (PhysicalPrefix.split_putSelected (F := ℝ) u v)
  funext j
  change realCoefficientSlice n (PhysicalPrefix.putSelected u v j.val) = 0
  have hj : PhysicalPrefix.putSelected u v j.val = 0 := congrFun h j
  rw [hj, map_zero]

end Readers

section Pattern

variable {p m b n h a k R : ℕ} {X A : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]

abbrev PatternWitness (br : Fin b → Branch k n R) := (i : Fin b) → (br i).Witness

abbrev PatternAncillary (A : Type*) (u : Fin b ↪o Fin m) (br : Fin b → Branch k n R) :=
  (A × (PhysicalPrefix.Unselected u → Fin n → ℂ)) × PatternWitness br

/-- The selected prefix with the full unselected tuple retained. The
additional normalized coefficients do not enter the pencil itself. -/
def patternPencil (B : A → ComplexRectBlock h (slots a)) (T : A → ComplexRectBlock a n)
    (u : Fin b ↪o Fin m) (ch : (i : Fin b) → PrefixKernelChart (h+(u i).val) (slots a) k)
    (br : Fin b → Branch k n R) (i : Fin b)
    (z : PatternAncillary A u br × (Fin i.val → Fin n → ℂ)) : Fin k → ComplexRectBlock n n :=
  PhysicalPrefix.selectedPencil B T u i (ch i) (z.1.1,z.2)

theorem contDiff_patternPencil (B : A → ComplexRectBlock h (slots a)) (T : A → ComplexRectBlock a n)
    (hB : ContDiff ℂ ∞ B) (hT : ContDiff ℂ ∞ T)
    (u : Fin b ↪o Fin m) (ch : (i : Fin b) → PrefixKernelChart (h+(u i).val) (slots a) k)
    (br : Fin b → Branch k n R) (i : Fin b) : ContDiff ℂ ∞ (patternPencil B T u ch br i) :=
  (PhysicalPrefix.contDiff_selectedPencil B T hB hT u i (ch i)).comp
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)

def patternCoefficient (u : Fin b ↪o Fin m) (br : Fin b → Branch k n R) (i : Fin b) :
    PatternAncillary A u br → (br i).Witness := fun z => z.2 i

theorem contDiff_patternCoefficient (u : Fin b ↪o Fin m) (br : Fin b → Branch k n R) (i : Fin b) :
    ContDiff ℂ ∞ (patternCoefficient (A := A) u br i) :=
  (contDiff_apply ℂ (fun i => (br i).Witness) i).comp contDiff_snd

/-- The actual pencil at a selected physical index, in the original
chronological order. It contains every preceding ordinary first. -/
def chronologicalPencil (B : A → ComplexRectBlock h (slots a)) (T : A → ComplexRectBlock a n)
    (u : Fin b ↪o Fin m) (ch : (i : Fin b) → PrefixKernelChart (h+(u i).val) (slots a) k)
    (z : A) (x : Fin m → Fin n → ℝ) (i : Fin b) : Fin k → ComplexRectBlock n n :=
  ambientPencil B T (ch i) (z,PhysicalPrefix.earlier (realBlockSlice m n x) (u i))

theorem patternPencil_actual (B : A → ComplexRectBlock h (slots a)) (T : A → ComplexRectBlock a n)
    (u : Fin b ↪o Fin m) (ch : (i : Fin b) → PrefixKernelChart (h+(u i).val) (slots a) k)
    (br : Fin b → Branch k n R) (z : A) (x : Fin m → Fin n → ℝ)
    (w : PatternWitness br) (i : Fin b) :
    patternPencil B T u ch br i (((z,unselectedRead u x),w),priorFirsts i (realBlockSlice b n (selectedRead u x))) =
      chronologicalPencil B T u ch z x i := by
  unfold patternPencil PhysicalPrefix.selectedPencil chronologicalPencil
  congr 1
  exact congrArg (fun rows => (z,rows))
    (PhysicalPrefix.mergeEarlier_actual (F := ℂ) u i (realBlockSlice m n x))

def patternSet (B : A → ComplexRectBlock h (slots a)) (T : A → ComplexRectBlock a n)
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ) (material : (Fin p → ℝ) × X → A)
    (U : Set ((Fin p → ℝ) × X)) (u : Fin b ↪o Fin m)
    (ch : (i : Fin b) → PrefixKernelChart (h+(u i).val) (slots a) k) (br : Fin b → Branch k n R) :
    Set ((Fin p → ℝ) × (X × PatternWitness br)) :=
  {z | (z.1,z.2.1) ∈ U ∧ ∀ i,
    (br i).equation (chronologicalPencil B T u ch (material (z.1,z.2.1)) (jet (z.1,z.2.1)) i)
      (z.2.2 i) (realCoefficientSlice n (jet (z.1,z.2.1) (u i))) = 0 ∧
    (br i).RegularAt (chronologicalPencil B T u ch (material (z.1,z.2.1)) (jet (z.1,z.2.1)) i)
      (z.2.2 i) (realCoefficientSlice n (jet (z.1,z.2.1) (u i)))}

/-- A complete pattern, including its complex projective coefficients,
has null parameter projection. The original raw lift fixes all material
inputs and independently reads the full ordinary tuple. -/
theorem pattern_projection_null
    (B : A → ComplexRectBlock h (slots a)) (T : A → ComplexRectBlock a n)
    (hB : ContDiff ℂ ∞ B) (hT : ContDiff ℂ ∞ T)
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ) (material : (Fin p → ℝ) × X → A)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (hjet : ContDiffOn ℝ ∞ jet U) (hmaterial : ContDiffOn ℝ ∞ material U)
    (hlift : ∀ z ∈ U, ∀ v : Fin m → Fin n → ℝ, ∃ t : Fin p → ℝ,
      fderiv ℝ jet z (t,0) = v ∧ fderiv ℝ material z (t,0) = 0)
    (u : Fin b ↪o Fin m) (ch : (i : Fin b) → PrefixKernelChart (h+(u i).val) (slots a) k)
    (br : Fin b → Branch k n R) (hR : k+2*(k-1) ≤ R) (hdim : Module.finrank ℝ X < b*k) :
    volume (Prod.fst '' patternSet B T jet material U u ch br) = 0 := by
  let W := PatternWitness br
  let V := PatternAncillary A u br
  let forget : ((Fin p → ℝ) × (X × W)) →L[ℝ] ((Fin p → ℝ) × X) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ X W).comp (ContinuousLinearMap.snd ℝ _ _))
  let jet' := fun z : (Fin p → ℝ) × (X × W) => selectedRead u (jet (forget z))
  let anc : ((Fin p → ℝ) × (X × W)) → V :=
    fun z => ((material (forget z),unselectedRead u (jet (forget z))),z.2.2)
  let U' := forget ⁻¹' U
  have hU' : IsOpen U' := hU.preimage forget.continuous
  have hj : ContDiffOn ℝ ∞ (jet ∘ forget) U' :=
    hjet.comp forget.contDiff.contDiffOn (fun _ hz => hz)
  have hm : ContDiffOn ℝ ∞ (material ∘ forget) U' :=
    hmaterial.comp forget.contDiff.contDiffOn (fun _ hz => hz)
  have hjet' : ContDiffOn ℝ ∞ jet' U' := (selectedRead u).contDiff.comp_contDiffOn hj
  have hanc : ContDiffOn ℝ ∞ anc U' :=
    (hm.prodMk ((unselectedRead u).contDiff.comp_contDiffOn hj)).prodMk
      (contDiff_snd.comp contDiff_snd).contDiffOn
  apply selectedBranches_projection_null br (patternPencil B T u ch br)
    (patternCoefficient (A := A) u br)
    (contDiff_patternPencil B T hB hT u ch br)
    (contDiff_patternCoefficient u br) jet' anc U' hU' hjet' hanc
    (patternSet B T jet material U u ch br)
  · intro z hz
    refine ⟨hz.1,?_,?_⟩
    · funext i
      change (br i).equation
        (patternPencil B T u ch br i (anc z,priorFirsts i (realBlockSlice b n (jet' z))))
        (z.2.2 i) (realCoefficientSlice n (jet (forget z) (u i))) = 0
      rw [show patternPencil B T u ch br i (anc z,priorFirsts i (realBlockSlice b n (jet' z))) =
        chronologicalPencil B T u ch (material (forget z)) (jet (forget z)) i from
          patternPencil_actual B T u ch br _ _ _ i]
      exact (hz.2 i).1
    · intro i
      change (br i).RegularAt
        (patternPencil B T u ch br i (anc z,priorFirsts i (realBlockSlice b n (jet' z))))
        (z.2.2 i) (realCoefficientSlice n (jet (forget z) (u i)))
      rw [show patternPencil B T u ch br i (anc z,priorFirsts i (realBlockSlice b n (jet' z))) =
        chronologicalPencil B T u ch (material (forget z)) (jet (forget z)) i from
          patternPencil_actual B T u ch br _ _ _ i]
      exact (hz.2 i).2
  · intro z hz v
    obtain ⟨t,htj,htm⟩ := hlift (forget z) hz.1 (PhysicalPrefix.putSelected u v)
    have hj₀ : DifferentiableAt ℝ jet (forget z) :=
      (hjet.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)
    have hm₀ : DifferentiableAt ℝ material (forget z) :=
      (hmaterial.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)
    have hjf := hj₀.hasFDerivAt.comp z forget.hasFDerivAt
    have hmf := hm₀.hasFDerivAt.comp z forget.hasFDerivAt
    have hsj : fderiv ℝ jet' z =
        (selectedRead u).comp ((fderiv ℝ jet (forget z)).comp forget) :=
      ((selectedRead u).hasFDerivAt.comp z hjf).fderiv
    have han := (hmf.prodMk ((unselectedRead u).hasFDerivAt.comp z hjf)).prodMk
      ((ContinuousLinearMap.snd ℝ X W).hasFDerivAt.comp z
        (hasFDerivAt_snd (𝕜 := ℝ) (p := z)))
    refine ⟨t,?_,?_⟩
    · rw [hsj]
      change selectedRead u (fderiv ℝ jet (forget z) (t,0)) = v
      rw [htj, selectedRead_put]
    · have heq : fderiv ℝ anc z = _ := han.fderiv
      rw [heq]
      change ((fderiv ℝ material (forget z) (t,0),
        unselectedRead u (fderiv ℝ jet (forget z) (t,0))),(0 : W)) = 0
      rw [htm,htj,unselectedRead_put]
      rfl
  · rw [Module.finrank_prod]
    exact selectedBranches_real_dimension br hR hdim

end Pattern

section FiniteCover

variable {p m b n h a k R : ℕ} {X A : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]

/-- A high-rank common zero at every selected chronological position.
All pivots are drawn from the actual finite prefix-chart menu. -/
def highRankPatterns (B : A → ComplexRectBlock h (slots a)) (T : A → ComplexRectBlock a n)
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ) (material : (Fin p → ℝ) × X → A)
    (U : Set ((Fin p → ℝ) × X)) (b k R : ℕ) : Set ((Fin p → ℝ) × X) :=
  {z | z ∈ U ∧ ∃ u : Fin b ↪o Fin m,
    ∃ ch : (i : Fin b) → PrefixKernelChart (h+(u i).val) (slots a) k, ∀ i,
      (∀ s : Fin k → ℂ, s ≠ 0 → R ≤
        (∑ j, s j • Matrix.of (chronologicalPencil B T u ch (material z) (jet z) i j)).rank) ∧
      ∀ j, ComplexPrefix.value (chronologicalPencil B T u ch (material z) (jet z) i j)
        (realCoefficientSlice n (jet z (u i))) = 0}

/-- The union is taken over all finite position, pivot and branch
choices before projection. No selected chart is required to remain
regular at any other point of the raw family. -/
theorem highRankPatterns_projection_null
    (B : A → ComplexRectBlock h (slots a)) (T : A → ComplexRectBlock a n)
    (hB : ContDiff ℂ ∞ B) (hT : ContDiff ℂ ∞ T)
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ) (material : (Fin p → ℝ) × X → A)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (hjet : ContDiffOn ℝ ∞ jet U) (hmaterial : ContDiffOn ℝ ∞ material U)
    (hlift : ∀ z ∈ U, ∀ v : Fin m → Fin n → ℝ, ∃ t : Fin p → ℝ,
      fderiv ℝ jet z (t,0) = v ∧ fderiv ℝ material z (t,0) = 0)
    (hR : k+2*(k-1) ≤ R) (hdim : Module.finrank ℝ X < b*k) :
    volume (Prod.fst '' highRankPatterns B T jet material U b k R) = 0 := by
  let V (u : Fin b ↪o Fin m) (ch : (i : Fin b) → PrefixKernelChart (h+(u i).val) (slots a) k)
      (br : Fin b → Branch k n R) := Prod.fst '' patternSet B T jet material U u ch br
  have hnull : ∀ u ch br, volume (V u ch br) = 0 :=
    fun u ch br => pattern_projection_null B T hB hT jet material U hU hjet hmaterial hlift u ch br hR hdim
  apply measure_mono_null (t := ⋃ u, ⋃ ch, ⋃ br, V u ch br) ?_
    (measure_iUnion_null fun u => measure_iUnion_null fun ch => measure_iUnion_null (hnull u ch))
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨hzU,u,ch,hp⟩ := hz
  have hh (i : Fin b) := zero_has_branch (chronologicalPencil B T u ch (material z) (jet z) i)
    (fun j => ambientPencil_symm B T (ch i) _ j) (hp i).1
    (realCoefficientSlice n (jet z (u i))) (hp i).2
  choose br w heq hreg using hh
  refine mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨ch,mem_iUnion.mpr ⟨br,?_⟩⟩⟩
  exact ⟨(z.1,(z.2,w)),⟨hzU,fun i => ⟨heq i,hreg i⟩⟩,rfl⟩

/-- The absolute 32S fee pays every pattern at once. The complex
projective coefficients have already been charged at their real size. -/
theorem absolute_pattern_projection_null (C : ℕ) :
    ∃ n₀ : ℕ, ∀ {n m h a p : ℕ} (X A : Type*)
      [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A],
      n₀ ≤ n → ∀ S : ℕ, n ≤ S^2 → S ≤ Nat.sqrt n+1 →
      Module.finrank ℝ X ≤ 5*n+n/20+C*S →
      ∀ (B : A → ComplexRectBlock h (slots a)) (T : A → ComplexRectBlock a n),
      ContDiff ℂ ∞ B → ContDiff ℂ ∞ T →
      ∀ (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ) (material : (Fin p → ℝ) × X → A)
        (U : Set ((Fin p → ℝ) × X)), IsOpen U → ContDiffOn ℝ ∞ jet U → ContDiffOn ℝ ∞ material U →
        (∀ z ∈ U, ∀ v : Fin m → Fin n → ℝ, ∃ t : Fin p → ℝ,
          fderiv ℝ jet z (t,0) = v ∧ fderiv ℝ material z (t,0) = 0) →
        volume (Prod.fst '' highRankPatterns B T jet material U (32*S) (S/4) (S+3)) = 0 := by
  obtain ⟨n₀,h₀⟩ := absoluteComplexStallRealFee C
  refine ⟨n₀,?_⟩
  intro n m h a p X A _ _ _ _ _ _ _ hn S hs hS hdim B T hB hT jet material U hU hj hm hl
  exact highRankPatterns_projection_null B T hB hT jet material U hU hj hm hl
    (quarterRoot_radical_budget S) (hdim.trans_lt (h₀ n hn S hs hS))

#print axioms pattern_projection_null
#print axioms highRankPatterns_projection_null
#print axioms absolute_pattern_projection_null

end FiniteCover

end CriticalEmbedding.Coefficients.ComplexStall
