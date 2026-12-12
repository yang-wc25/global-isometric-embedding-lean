import CriticalEmbedding.SignedPencils.P04.CoordinatedColumnSampling
import CriticalEmbedding.SignedPencils.P03.NativeExactRegisteredGroups

/-! # The leading cubic slice of the actual registered rows

At a fixed material mark the held table and the named output split are
independent of the optional four-column perturbation. The complete shape
is consequently an affine function of the actual first Fourier readings.
This fact is proved from the original primitive column identities. The
leading jet retains the stated frozen held contribution and the actual
second readings; its slow material error is estimated separately.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module Set Filter Topology Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 CriticalEmbedding.Stress SignedPencilScratch
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.FundedGraph CriticalEmbedding.SignedPencils.P03
open scoped ContDiff BigOperators

private theorem smoothRankOneField {X A W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set X} {f : X → StrongDual ℝ A} {g : X → W}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z => (f z).smulRight (g z)) U := by
  let L : (A →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] A →L[ℝ] W := ContinuousLinearMap.smulRightL ℝ A W
  have smooth := (L.contDiff.comp_contDiffOn hf).clm_apply hg
  exact smooth

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096


variable {n q m s v d p : ℕ} {S F Y I Reg Lab Donor Copy : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype I] [Fintype Lab] [Fintype Donor] [Fintype Copy]

local notation "Data" => RegisteredMaterialGroupData Reg Lab Donor Copy F Y n q m s v d p
local notation "Cov" => StrongDual ℝ (Eu n)
local notation "Vertical" => Fin (verticalSlotCount n) → ℝ
local notation "Held" => PencilStressCoordinates n →ₗ[ℝ] Vertical

/-- The affine full shape uses the original held table and the original
named split. Its only variable is the physical first Fourier reading. -/
def registeredLeadingValueShape (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (b : Basis (Fin n) ℝ (Eu n)) (split : F ≃ₗ[ℝ] (Vertical × Y)) (held : Held)
    (β : I → Cov) (mask : I → ℝ) (values : I → Y) : S →L[ℝ] F :=
  let source := (registeredStressCoordinates b j).toContinuousLinearEquiv.toContinuousLinearMap
  let target := split.symm.toContinuousLinearEquiv.toContinuousLinearMap
  (target.comp ((ContinuousLinearMap.inl ℝ Vertical Y).comp held.toContinuousLinearMap)).comp source +
    (target.comp (ContinuousLinearMap.inr ℝ Vertical Y)).comp
      ((exactColumnResidual (terminalCovectorBasis b) β mask values).comp source)

theorem registeredLeadingValueShape_split (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (b : Basis (Fin n) ℝ (Eu n)) (split : F ≃ₗ[ℝ] (Vertical × Y)) (held : Held)
    (β : I → Cov) (mask : I → ℝ) (values : I → Y) (u : S) :
    split (registeredLeadingValueShape j b split held β mask values u) =
      (held (registeredStressCoordinates b j u),
        exactColumnResidual (terminalCovectorBasis b) β mask values (registeredStressCoordinates b j u)) := by
  change split (split.symm (held (registeredStressCoordinates b j u),0) +
    split.symm (0,exactColumnResidual (terminalCovectorBasis b) β mask values (registeredStressCoordinates b j u))) = _
  rw [map_add,split.apply_symm_apply,split.apply_symm_apply]
  exact Prod.ext (add_zero _) (zero_add _)

/-- Regularity is supplied by the finite original masked-square sum,
without any smoothness premise on a separately chosen full-shape map. -/
theorem registeredLeadingValueShape_smooth (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (b : Basis (Fin n) ℝ (Eu n)) (split : F ≃ₗ[ℝ] (Vertical × Y)) (held : Held)
    (β : I → Cov) (mask : I → ℝ) : ContDiff ℝ ∞ (registeredLeadingValueShape j b split held β mask) := by
  have hr : ContDiff ℝ ∞ (exactColumnResidual (terminalCovectorBasis b) β mask : (I → Y) → _) := by
    unfold exactColumnResidual
    apply ContDiff.sum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ (PencilStressCoordinates n) Y
      (mask i • measuredSquareRow (terminalCovectorBasis b) (β i))).contDiff.comp
        (contDiff_apply ℝ (fun _ : I => Y) i)
  unfold registeredLeadingValueShape
  exact contDiff_const.add (contDiff_const.clm_comp (hr.clm_comp contDiff_const))

/-- A genuine registered stack is the affine model once its entire held
operator and residual agree. This is equality of the full physical shape,
not just equality on the held kernel or at one tensor. -/
theorem registered_full_eq_leading_values (A : Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (b : Basis (Fin n) ℝ (Eu n)) (split : F ≃ₗ[ℝ] (Vertical × Y)) (held : Held)
    (β : I → Cov) (mask : I → ℝ) (values : I → Y)
    (hb : A.primal = b) (ht : A.split = split) (hh : A.held = held)
    (hr : A.residual = (exactColumnResidual (terminalCovectorBasis b) β mask values).toLinearMap) :
    A.full j = registeredLeadingValueShape j b split held β mask values := by
  obtain ⟨a,hs,hsplit,_⟩ := A.installed j
  apply ContinuousLinearMap.ext
  intro u
  apply split.injective
  rw [registeredLeadingValueShape_split]
  have h := a.stack u
  rw [hsplit,ht,hs,hb,hh,hr] at h
  exact h

/-- The full-shape equality is already forced by the primitive physical
columns used by the actual packet. No extra all-stress equality is needed. -/
theorem registered_full_eq_leading_primitive (A : Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (b : Basis (Fin n) ℝ (Eu n)) (split : F ≃ₗ[ℝ] (Vertical × Y)) (held : Held)
    (β : I → Cov) (mask : I → ℝ) (values : I → Y)
    (hb : A.primal = b) (ht : A.split = split) (hh : A.held = held)
    (hc : ∀ h : Fin ((n+1).choose 2), registeredPrimitiveResidual A h =
      ∑ i, originalMaskedSquareEntry (terminalCovectorBasis b) β mask i h • values i) :
    A.full j = registeredLeadingValueShape j b split held β mask values := by
  have hres := registered_residual_eq_exact_columns A β mask values (by
    intro h
    simpa only [hb] using hc h)
  apply registered_full_eq_leading_values A j b split held β mask values hb ht hh
  simpa only [hb] using hres

section MovingFields

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Moving covectors and masks give a smooth original residual operator.
The proof assembles the actual primitive entries, so the assertion is
independent of any global trivialization of a stress or normal bundle. -/
theorem registered_exact_residual_fields_smooth
    (b : Basis (Fin n) ℝ (Eu n)) (β : P → I → Cov) (mask : P → I → ℝ) (values : P → I → Y)
    (U : Set P) (hβ : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) U)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun z => mask z i) U)
    (hvalues : ∀ i, ContDiffOn ℝ ∞ (fun z => values z i) U) :
    ContDiffOn ℝ ∞ (fun z => exactColumnResidual (terminalCovectorBasis b) (β z) (mask z) (values z)) U := by
  let basis := terminalCovectorBasis b
  let coefficient := fun z i h => originalMaskedSquareEntry basis (β z) (mask z) i h
  have hc (i : I) (h : Fin ((n+1).choose 2)) : ContDiffOn ℝ ∞ (fun z => coefficient z i h) U := by
    let L := basis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
    let Q := measuredStressMaterialOperator (ContinuousLinearMap.id ℝ (PencilStressCoordinates n)) L (Pi.single h 1)
    exact (hmask i).mul ((Q.contDiff.comp_contDiffOn (hβ i)).clm_apply (hβ i))
  let column := fun z h => ∑ i, coefficient z i h • values z i
  have hcolumn (h : Fin ((n+1).choose 2)) : ContDiffOn ℝ ∞ (fun z => column z h) U :=
    ContDiffOn.sum fun i _ => (hc i h).smul (hvalues i)
  let assembled := fun z => ∑ h : Fin ((n+1).choose 2),
    (ContinuousLinearMap.proj h : PencilStressCoordinates n →L[ℝ] ℝ).smulRight (column z h)
  have hs : ContDiffOn ℝ ∞ assembled U := by
    apply ContDiffOn.sum
    intro h _
    exact (ContinuousLinearMap.smulRightL ℝ (PencilStressCoordinates n) Y
      (ContinuousLinearMap.proj h : PencilStressCoordinates n →L[ℝ] ℝ)).contDiff.comp_contDiffOn (hcolumn h)
  apply hs.congr
  intro z _
  apply ContinuousLinearMap.ext
  intro a
  have ha : (∑ h : Fin ((n+1).choose 2), a h • Pi.single h (1:ℝ)) = a := by
    funext h
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    exactColumnResidual basis (β z) (mask z) (values z) a =
        exactColumnResidual basis (β z) (mask z) (values z) (∑ h, a h • Pi.single h (1:ℝ)) :=
      congrArg (exactColumnResidual basis (β z) (mask z) (values z)) ha.symm
    _ = ∑ h, a h • column z h := by simp only [map_sum,map_smul,exactColumnResidual_single] <;> rfl
    _ = assembled z a := by
      simp only [assembled,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply]

/-- All three occurrences of the material covector and the actual
normal inclusion remain in the smooth leading derivative. -/
theorem registered_residual_leading_fields_smooth
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (β : P → I → Cov) (mask : P → I → ℝ)
    (includeResidual : P → Y →L[ℝ] F) (velocity : P → I → Y) (U : Set P)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) U)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun z => mask z i) U)
    (hinclusion : ContDiffOn ℝ ∞ includeResidual U)
    (hvelocity : ∀ i, ContDiffOn ℝ ∞ (fun z => velocity z i) U) :
    ContDiffOn ℝ ∞ (fun z => residualShapeDerivative j (β z) (mask z) (includeResidual z) (velocity z)) U := by
  unfold residualShapeDerivative
  apply ContDiffOn.sum
  intro i _
  have hsq := ((ambientMixedAngularPencil j).contDiff.comp_contDiffOn (hβ i)).clm_apply (hβ i)
  have hv := (hmask i).smul (hinclusion.clm_apply (hvelocity i))
  have inner := ((ContinuousLinearMap.smulRightL ℝ S F).contDiff.comp_contDiffOn hsq).clm_apply hv
  exact smoothRankOneField (W := S →L[ℝ] F) (hβ i) inner

/-- The actual field inputs pay joint smoothness of the two operators
used by the marked cubic election. The second operator is the stated
held-plus-velocity model, with no assertion that its slow error vanishes. -/
theorem registered_leading_shape_jet_fields_smooth
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (b : Basis (Fin n) ℝ (Eu n))
    (split : P → F ≃ₗ[ℝ] (Vertical × Y)) (held : P → Held) (H : P → Eu n →L[ℝ] S →L[ℝ] F)
    (β : P → I → Cov) (mask : P → I → ℝ) (values velocity : P → I → Y) (U : Set P)
    (hsplit : ContDiffOn ℝ ∞ (fun z => (split z).symm.toContinuousLinearEquiv.toContinuousLinearMap) U)
    (hheld : ContDiffOn ℝ ∞ (fun z => (held z).toContinuousLinearMap) U)
    (hH : ContDiffOn ℝ ∞ H U) (hβ : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) U)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun z => mask z i) U)
    (hvalues : ∀ i, ContDiffOn ℝ ∞ (fun z => values z i) U)
    (hvelocity : ∀ i, ContDiffOn ℝ ∞ (fun z => velocity z i) U) :
    let includeResidual := fun z => (split z).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ Vertical Y)
    ContDiffOn ℝ ∞ (fun z => registeredLeadingValueShape j b (split z) (held z) (β z) (mask z) (values z)) U ∧
      ContDiffOn ℝ ∞ (fun z => H z + residualShapeDerivative j (β z) (mask z) (includeResidual z) (velocity z)) U := by
  intro includeResidual
  have hres := registered_exact_residual_fields_smooth b β mask values U hβ hmask hvalues
  have hi : ContDiffOn ℝ ∞ includeResidual U := hsplit.clm_comp contDiffOn_const
  refine ⟨?_,hH.add (registered_residual_leading_fields_smooth j β mask includeResidual velocity U hβ hmask hi hvelocity)⟩
  exact ((hsplit.clm_comp (contDiffOn_const.clm_comp hheld)).clm_comp contDiffOn_const).add
    (hi.clm_comp (hres.clm_comp contDiffOn_const))

/-- Joint regularity on the open material patch follows from its primitive
rows. The jet here is the stated leading model, with its held term intact. -/
theorem registered_primitive_shape_jet_fields_smooth (data : P → Data)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (b : Basis (Fin n) ℝ (Eu n))
    (split : P → F ≃ₗ[ℝ] (Vertical × Y)) (held : P → Held) (H : P → Eu n →L[ℝ] S →L[ℝ] F)
    (β : P → I → Cov) (mask : P → I → ℝ) (values velocity : P → I → Y) (U : Set P) (hU : IsOpen U)
    (hb : ∀ z ∈ U, (data z).primal = b) (ht : ∀ z ∈ U, (data z).split = split z)
    (hh : ∀ z ∈ U, (data z).held = held z)
    (hc : ∀ z ∈ U, ∀ h : Fin (Nat.choose (n+1) 2), registeredPrimitiveResidual (data z) h =
      ∑ i, originalMaskedSquareEntry (terminalCovectorBasis b) (β z) (mask z) i h • values z i)
    (hsplit : ContDiffOn ℝ ∞ (fun z => (split z).symm.toContinuousLinearEquiv.toContinuousLinearMap) U)
    (hheld : ContDiffOn ℝ ∞ (fun z => (held z).toContinuousLinearMap) U)
    (hH : ContDiffOn ℝ ∞ H U) (hβ : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) U)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun z => mask z i) U)
    (hvalues : ∀ i, ContDiffOn ℝ ∞ (fun z => values z i) U)
    (hvelocity : ∀ i, ContDiffOn ℝ ∞ (fun z => velocity z i) U) :
    let includeResidual := fun z => (split z).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ Vertical Y)
    ∀ x ∈ U, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (fun w => (data w).full j) z ∧
      ContDiffAt ℝ ∞ (fun w => H w + residualShapeDerivative j (β w) (mask w) (includeResidual w) (velocity w)) z := by
  intro includeResidual x hx
  have model := registered_leading_shape_jet_fields_smooth j b split held H β mask values velocity U
    hsplit hheld hH hβ hmask hvalues hvelocity
  have actual : ContDiffOn ℝ ∞ (fun z => (data z).full j) U := by
    apply model.1.congr
    intro z hz
    exact registered_full_eq_leading_primitive (data z) j b (split z) (held z) (β z) (mask z)
      (values z) (hb z hz) (ht z hz) (hh z hz) (hc z hz)
  filter_upwards [hU.mem_nhds hx] with z hz
  exact ⟨actual.contDiffAt (hU.mem_nhds hz),model.2.contDiffAt (hU.mem_nhds hz)⟩

end MovingFields

section OriginalSpray

variable {E H M Slow Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {N : ℕ}

local notation "Amb" => Eu N
local notation "Cols" => Eu 4 →L[ℝ] Amb
local notation "Raw" => OldLine n → Cols
local notation "Jet" => Eu n →L[ℝ] S →L[ℝ] F

/-- The P03 signed pair enters the P04 cubic slice directly from its
original primitive columns. The frozen held jet is an explicit leading
term. All remaining slow derivatives continue to belong to the later
material error estimate. -/
theorem coordinated_cubic_pair_of_registered_primitive
    (data : Raw × Z → Data) (square : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (jet : Raw × Z → Jet) (x : Z) (heldJet : Jet)
    (reference : M → Amb) (foot : Slow → M) (energy cutoff : OldLine n → Slow → ℝ)
    (columns : OldLine n → Slow → Cols) (mark : Slow)
    (hnormal : ∀ i u, columns i mark u ∈ normalSpace (I := IM) reference (foot mark))
    (reader : normalSpace (I := IM) reference (foot mark) ≃L[ℝ] Y)
    (henergy : ∀ i, 0 < energy i mark) (hplateau : ∀ i, cutoff i mark = 1)
    (harmonicBasis : OldLine n → Eu 4 ≃ₗ[ℝ] Eu 4) (angle : OldLine n → Real.Angle)
    (hrank : ∀ i, 3 ≤ finrank ℝ
      ((columns i mark).codRestrict (normalSpace (I := IM) reference (foot mark)) (hnormal i)).range)
    (β : OldLine n → Cov) (mask : OldLine n → ℝ)
    (hpair : RegisteredSignedGroupPair (data (0,x)) square β mask)
    (stress : ((data (0,x)).full square).ker) (hne : stress ≠ 0) :
    let axes := fun i => ![harmonicBasis i (fourHarmonicColumn (angle i)),
      harmonicBasis i (fourHarmonicVelocity (angle i))]
    let sample := globalSprayCoordinatePair (IM := IM) reference foot energy cutoff columns mark hnormal reader axes
    let includeResidual := (data (0,x)).split.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ Vertical Y)
    (∀ᶠ raw in 𝓝 0, (data (raw,x)).primal = (data (0,x)).primal ∧
      (data (raw,x)).split = (data (0,x)).split ∧ (data (raw,x)).held = (data (0,x)).held ∧
      ∀ h : Fin ((n+1).choose 2), registeredPrimitiveResidual (data (raw,x)) h =
        ∑ i, originalMaskedSquareEntry (terminalCovectorBasis (data (0,x)).primal) β mask i h • sample raw i 0) →
    (∀ᶠ raw in 𝓝 0, jet (raw,x) = heldJet +
      residualShapeDerivative square β mask includeResidual (fun i => sample raw i 1)) →
    ∃ positive negative : CoordinatedReferenceCubicMarkRows (Y := Y) (IM := IM) n
      reference foot energy cutoff columns square (fun z => (data z).full square) jet x,
      positive.y = mark ∧ negative.y = mark ∧ HEq positive.reader reader ∧ HEq negative.reader reader ∧
      positive.stress = stress ∧ negative.stress = stress ∧ positive.sign = 1 ∧ negative.sign = -1 ∧
      positive.β = β ∧ negative.β = β ∧ positive.mask = mask ∧ negative.mask = mask := by
  intro axes sample includeResidual hcolumns hjet
  let values := registeredLeadingValueShape square (data (0,x)).primal (data (0,x)).split (data (0,x)).held β mask
  refine coordinated_cubic_marks_of_registered_pair (IM := IM) data square jet x reference foot energy cutoff columns
    mark hnormal reader henergy hplateau harmonicBasis angle hrank β mask values (fun _ => heldJet) ?_ hpair stress hne
  refine ⟨(registeredLeadingValueShape_smooth square (data (0,x)).primal (data (0,x)).split
    (data (0,x)).held β mask).contDiffAt,contDiffAt_const,?_⟩
  filter_upwards [hcolumns,hjet] with raw hc hd
  exact ⟨registered_full_eq_leading_primitive (data (raw,x)) square (data (0,x)).primal (data (0,x)).split
    (data (0,x)).held β mask (fun i => sample raw i 0) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2,hd⟩

end OriginalSpray
end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registeredLeadingValueShape_smooth
#print axioms CriticalEmbedding.SignedPencils.P04.registered_full_eq_leading_primitive
#print axioms CriticalEmbedding.SignedPencils.P04.coordinated_cubic_pair_of_registered_primitive
#print axioms CriticalEmbedding.SignedPencils.P04.registered_leading_shape_jet_fields_smooth
#print axioms CriticalEmbedding.SignedPencils.P04.registered_primitive_shape_jet_fields_smooth
