import CriticalEmbedding.Feedback.PhysicalOwnerObserver

/-! Full real and imaginary quartic rows at the same physical
point. A chart change acts on both bilinear arguments before their
symmetric quotient. The assertion keeps the given material phases. -/
noncomputable section
open Set Function IsManifold Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Classical InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Register" => ((ℕ⊕ℕ) →₀ ℤ)
local notation "Form" => ChartForm X

private abbrev ownerPullbackDual (m : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E m →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := CriticalEmbedding.E m) (F := ℝ)
attribute [local instance 2300] ownerPullbackDual

private abbrev ownerPullbackTensor (m : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E m →L[ℝ] CriticalEmbedding.E m →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := CriticalEmbedding.E m)
    (F := CriticalEmbedding.E m →L[ℝ] ℝ)
attribute [local instance 2300] ownerPullbackTensor

open Correction.Phase1 Correction.IntegerCarriers
variable {idx S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Key" => (ℕ⊕ℕ)

theorem owner_quartic_row_identity (site : MixedPhysicalSite Key idx n M)
    (φ : Key → M → ℝ) (osc : Key → ℝ) (U V Z : MixedPhysicalWeight Key n M) (p : Fin 3)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (o i : idx) (z : X) (hz : z ∈ (site.chart o).target)
    (mask : X → ℝ) (hit : mask z ≠ 0 → (site.chart o).symm z ∈ (site.chart i).source)
    (m : Register) :
    let L := site.withMaterialPhases φ osc
    let C := fun b => U.carriers (L.phase b) (L.wavelength b)
    let D₁ := fun b => V.carriers (L.phase b) (L.wavelength b)
    let E₀ := fun b => Z.carriers (L.phase b) (L.wavelength b)
    let F := fun l => -quarticIntegerBinary (C o) (D₁ o) (E₀ o) (site.chart o) z l p
    let rows := quarticFoldedSourceRows j (C i) (D₁ i) (E₀ i)
      (site.chart o) (site.chart i) m p mask
    rows.1 z = mask z • integerFeedbackStressRead j (-((F m).1 + (F (-m)).1)) ∧
    rows.2 z = mask z • integerFeedbackStressRead j ((F m).2 - (F (-m)).2) := by
  intro L C D₁ E₀ F rows
  let e := site.chart o
  let ob := site.chart i
  let R := (ob : M → X) ∘ (e.symm : X → M)
  let J := fderiv ℝ R z
  let Q := fun l => quarticIntegerBinary (C i) (D₁ i) (E₀ i) ob (R z) l p
  let H := fun l => quarticIntegerBinary (C o) (D₁ o) (E₀ o) e z l p
  let A := (Q m).1 + (Q (-m)).1
  let D₀ := (Q (-m)).2 - (Q m).2
  change mask z • integerFeedbackStressRead j (A.bilinearComp J J) = _ ∧
    mask z • integerFeedbackStressRead j (D₀.bilinearComp J J) = _
  by_cases off : mask z = 0
  · simp only [off,zero_smul,and_self]
  have active := hit off
  have entry (l : Register) (u v : X) :
      (Q l).1 (J u) (J v) = (H l).1 u v ∧ (Q l).2 (J u) (J v) = (H l).2 u v := by
    have same := L.forcing_chart_transition U V Z p o i z u v hz active
      (U.materialAgreement_of_pullback site φ osc hz active)
      (fun _ => V.materialAgreement_of_pullback site φ osc hz active)
      (fun _ => Z.materialAgreement_of_pullback site φ osc hz active)
    have a := quarticIntegerBinary_apply (C i) (D₁ i) (E₀ i) ob (R z) (J u) (J v) l p
    have b := quarticIntegerBinary_apply (C o) (D₁ o) (E₀ o) e z u v l p
    have re := congrArg (fun q : (Register →₀ ℝ) × (Register →₀ ℝ) => q.1 l) same
    have im := congrArg (fun q : (Register →₀ ℝ) × (Register →₀ ℝ) => q.2 l) same
    exact ⟨a.1.trans (re.symm.trans b.1.symm),a.2.trans (im.symm.trans b.2.symm)⟩
  have first : A.bilinearComp J J = -((F m).1+(F (-m)).1) := by
    change A.bilinearComp J J = -((-H m).1+(-H (-m)).1)
    ext u v
    simp only [A,Prod.fst_neg,ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.add_apply,(entry m u v).1,(entry (-m) u v).1]
    ring
  have second : D₀.bilinearComp J J = (F m).2-(F (-m)).2 := by
    change D₀.bilinearComp J J = (-H m).2-(-H (-m)).2
    ext u v
    simp only [D₀,Prod.snd_neg,ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.sub_apply,(entry m u v).2,(entry (-m) u v).2]
    ring
  rw [first,second] <;> exact ⟨rfl,rfl⟩

#print axioms owner_quartic_row_identity

theorem owner_primary_row_identity (site : MixedPhysicalSite Key idx n M)
    (φ : Key → M → ℝ) (osc : Key → ℝ) (U : MixedPhysicalWeight Key n M)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (o i : idx) (z : X) (hz : z ∈ (site.chart o).target)
    (mask : X → ℝ) (hit : mask z ≠ 0 → (site.chart o).symm z ∈ (site.chart i).source)
    (m : Register) :
    let L := site.withMaterialPhases φ osc
    let C := fun b => U.carriers (L.phase b) (L.wavelength b)
    let F := integerGramBinary (C o) (C o) (site.chart o) z
    let rows := quarticFoldedSourceRows j (C i) (C i) (C i)
      (site.chart o) (site.chart i) m 0 mask
    rows.1 z = mask z • integerFeedbackStressRead j (-((F m).1 + (F (-m)).1)) ∧
    rows.2 z = mask z • integerFeedbackStressRead j ((F m).2 - (F (-m)).2) := by
  simpa only [quarticIntegerBinary,neg_neg] using
    owner_quartic_row_identity site φ osc U U U 0 j o i z hz mask hit m

#print axioms owner_primary_row_identity
end CriticalEmbedding.Feedback.PhysicalBand
