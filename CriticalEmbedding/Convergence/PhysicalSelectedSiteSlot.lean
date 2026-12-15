import CriticalEmbedding.Convergence.PhysicalSelectedPrimaryRows
import CriticalEmbedding.Coefficients.NativeOriginalAngularQuadrature
import CriticalEmbedding.Endpoint.PrimaryFeedbackAssembly

/-! Place the freshly priced centre (not the older spatially varying
cutoff) in the original chart × site × singleton × atom order. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister

variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000

open MeasureTheory
set_option Elab.async false
set_option maxRecDepth 4000
variable {I₁ : Type*} [Fintype I₁] {angle : I₁ → Type*} [∀ i, MeasurableSpace (angle i)]
    {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))

/-- Keep even the singleton in the native flattening: coincident atoms
and coincident spatial points may not identify two different letters. -/
abbrev selectedSiteLayout :=
  Σ p : (Σ i : I₁, Fin (points i)), Fin 1 × Fin (atoms p.1 p.2).count

variable {base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
variable (Z : ∀ i : I₁, Fin (points i) → angle i → FixedGaussianMaterial (show MixedPhysicalSite (ℕ ⊕ ℕ) L n M from base))
    (jac α : ∀ i, Fin (points i) → ℝ) (intensity : ∀ i, Fin (points i) → angle i → ℝ)

/-- The true field before the positive atomic rule is applied. -/
abbrev selectedSitePrimary (i : I₁) (p : Fin (points i)) : GlobalSamplingPrimary (angle i) n M :=
  (FixedGaussianMaterial.family (freshRadialPhysical (site := base) (Θ := angle i) (Z i p) (α i p))).reweight
    (fun θ ↦ jac i p * ((α i p)^2 * intensity i p θ))

/-- The seven fields of the original single-register constructor in its
own order. No change of address is performed after flattening. -/
def selectedSiteRegister (d : ℝ) : Weight :=
  let J := selectedSiteLayout atoms
  let σ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let row := fun j : J ↦ (atoms j.1.1 j.1.2).positions
    (selectedSitePrimary Z jac α intensity j.1.1 j.1.2)
  ⟨⟨Fintype.card J,0,fun a ↦ (row (σ a)).realPosition (σ a).2.2,
    fun a ↦ (row (σ a)).imagPosition (σ a).2.2,contMDiff_const,
    fun a ↦ (row (σ a)).realSmooth (σ a).2.2,fun _ ↦ d^2⟩,sampledPrimaryLabel⟩

def selectedSiteMaterial (a : Fin (Fintype.card (selectedSiteLayout atoms))) :
    FixedGaussianMaterial (show MixedPhysicalSite (ℕ ⊕ ℕ) L n M from base) :=
  let j := (Fintype.equivFin (selectedSiteLayout atoms)).symm a
  let i := j.1.1
  let p := j.1.2
  freshRadialPhysical (site := base) (Θ := angle i) (Z i p) (α i p) ((atoms i p).point j.2.2)

def selectedSitePhases (other : Key → M → ℝ) : Key → M → ℝ
  | .inl a => if ha : a < Fintype.card (selectedSiteLayout atoms)
              then (selectedSiteMaterial atoms Z α ⟨a,ha⟩).extension.phase else other (.inl a)
  | .inr a => other (.inr a)

def selectedSiteWaves (d : ℝ) (later : Key → ℝ) : Key → ℝ
  | .inl a => if a < Fintype.card (selectedSiteLayout atoms) then d^2 else later (.inl a)
  | .inr a => later (.inr a)

variable (d : ℝ) (other : Key → M → ℝ) (later : Key → ℝ)
local notation "U₀" => selectedSiteRegister atoms Z jac α intensity d
local notation "L₀" => base.withMaterialPhases (selectedSitePhases atoms Z α other)
  (selectedSiteWaves atoms d later)

theorem selected_slot_positions (slot : Fin (U₀).weight.count) :
    let j := (Fintype.equivFin (selectedSiteLayout atoms)).symm slot
    let i := j.1.1
    let p := j.1.2
    let Q := atoms i p
    let V := freshRadialSelected (freshRadialPhysical (site := base) (Θ := angle i) (Z i p) (α i p))
      (jac i p) (α i p) (intensity i p) Q.point Q.weight
    (U₀).label slot = Finsupp.single (.inl slot.val : Key) 1 ∧
    (U₀).weight.realField slot = V.realPosition j.2.2 ∧
    (U₀).weight.imagField slot = V.imagPosition j.2.2 := by
  exact ⟨rfl,rfl,rfl⟩
#print axioms selected_slot_positions

/-- The charged aperture can erase the material body at α=0.  The
phase identity on the original body is needed only for positive mass. -/
theorem selected_slot_owner (slot : Fin (U₀).weight.count) :
    let j := (Fintype.equivFin (selectedSiteLayout atoms)).symm slot
    let i := j.1.1
    let p := j.1.2
    let θ := (atoms i p).point j.2.2
    let T := Z i p θ
    let src := selectedSiteMaterial atoms Z α slot
    let key : Key := .inl slot.val
    let mass := (atoms i p).weight j.2.2 * (jac i p * ((α i p)^2 * intensity i p θ))
    src.source = T.source ∧ src.center = T.center ∧ src.width = T.width ∧
    src.frequency = T.frequency ∧ (L₀).wavelength src.source key = d^2 ∧
    (mass ≠ 0 → EqOn ((L₀).phase src.source key)
      (GaussianPrimary.phase T.frequency T.center) T.body) := by
  intro j i p θ T src key mass
  have choice : α i p = 0 ∨ src = T := by
    by_cases h : α i p = 0
    · exact Or.inl h
    · exact Or.inr (if_neg h)
  have wave : (L₀).wavelength src.source key = d^2 := by
    change selectedSiteWaves atoms d later (.inl slot.val) = d^2
    exact if_pos slot.isLt
  rcases choice with dead | same
  · have zero : mass = 0 := by simp [mass,dead]
    have gone : src = T.masked (fun _ ↦ 0) contDiff_const := if_pos dead
    refine ⟨?_,?_,?_,?_,wave,fun ne ↦ (ne zero).elim⟩ <;> rw [gone] <;> rfl
  · rw [same] at wave ⊢
    refine ⟨rfl,rfl,rfl,rfl,wave,?_⟩
    intro _ y hy
    change selectedSitePhases atoms Z α other (.inl slot.val) (T.chart.symm y) = _
    have ph : selectedSitePhases atoms Z α other (.inl slot.val) = src.extension.phase :=
      dif_pos slot.isLt
    rw [ph,same]
    exact T.extension.agrees (T.extension.bodyIn hy)
#print axioms selected_slot_owner

/-- The same original sample pays the tensor and the projected source.
The only slot premise is that the word is the actual double of this
letter, computed in its own chart. Neither field equality is an input. -/
theorem selected_slot_joint (hj : ∀ i p, 0 ≤ jac i p) (hi : ∀ i p θ, 0 ≤ intensity i p θ)
    {S F : Type*} {q : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (slot : Fin (U₀).weight.count) («D» : MixedIntegerWord Key L S F n q)
    (dbl : «D».label = Finsupp.single (.inl slot.val : Key) 2)
    (owner : «D».source = (selectedSiteMaterial atoms Z α slot).source)
    (mask : X → ℝ) (inside : tsupport mask ⊆ ((L₀).chart «D».source).target)
    (z : X) (s : S) :
    let node := (Fintype.equivFin (selectedSiteLayout atoms)).symm slot
    let i := node.1.1
    let p := node.1.2
    let Q := atoms i p
    let a := node.2.2
    let θ := Q.point a
    let T := Z i p θ
    let V := freshRadialSelected (freshRadialPhysical (site := base) (Θ := angle i) (Z i p) (α i p))
      (jac i p) (α i p) (intensity i p) Q.point Q.weight
    let mass := Q.weight a * (jac i p * ((α i p)^2 * intensity i p θ))
    let e := (L₀).chart «D».source
    let W := «D».withFoldedSource j L₀ U₀ U₀ U₀ 0 mask
    let phase := materialIntegerPhase (Finsupp.single (.inl slot.val : Key) 1)
      ((L₀).phase «D».source) ((L₀).wavelength «D».source)
    let symbol := recoveredPair (phase z) (fderiv ℝ T.nativeReal z) (fderiv ℝ T.nativeImag z)
    V.chartMean e a z = mass • (FixedGaussianMaterial.family (Z i p)).chartMean e θ z ∧
      ((W.forcing.1 z s:ℂ)+Complex.I*(W.forcing.2 z s:ℂ))/2 =
        (mass:ℂ)*((mask z:ℂ)*squareStress j symbol s/2) := by
  intro node i p Q a θ T V mass e W phase symbol
  have pos := selected_slot_positions atoms Z jac α intensity d slot
  have addr := selected_slot_owner atoms Z jac α intensity d other later slot
  have same : «D».source = T.source := owner.trans addr.1
  have chart : e = T.chart := by change base.chart «D».source = base.chart T.source; rw [same]
  exact selected_primary_joint (Z i p) (jac i p) (α i p) (intensity i p) Q.point Q.weight a
    (hj i p) (hi i p) (fun a ↦ (Q.positive a).le) j L₀ U₀ (fun _ ↦ rfl) slot «D» dbl mask
    inside z s pos.2.1 pos.2.2 chart
#print axioms selected_slot_joint
/-- Supply the exact four inputs of selected_history_rectangles for the
corresponding slot; the row's own installed width is the charged width.
In particular no comparison between χ(x) and α(c) takes place here. -/
theorem selected_slot_interface (slot : Fin (U₀).weight.count) (o : L)
    (owner : o = (selectedSiteMaterial atoms Z α slot).source)
    (shared : d = ((selectedSiteMaterial atoms Z α slot).width:ℝ)) :
    let node := (Fintype.equivFin (selectedSiteLayout atoms)).symm slot
    let i := node.1.1
    let p := node.1.2
    let Q := atoms i p
    let a := node.2.2
    let T := Z i p (Q.point a)
    let key : Key := .inl slot.val
    let V := freshRadialSelected (freshRadialPhysical (site := base) (Θ := angle i) (Z i p) (α i p))
      (jac i p) (α i p) (intensity i p) Q.point Q.weight
    let mass := Q.weight a * (jac i p * ((α i p)^2 * intensity i p (Q.point a)))
    (L₀).chart o = T.chart ∧
    (U₀).weight.realField slot = V.realPosition a ∧
    (U₀).weight.imagField slot = V.imagPosition a ∧
    (mass ≠ 0 → (L₀).wavelength o key = (T.width:ℝ)^2 ∧
      EqOn ((L₀).phase o key) (GaussianPrimary.phase T.frequency T.center) T.body) := by
  intro node i p Q a T key V mass
  have pos := selected_slot_positions atoms Z jac α intensity d slot
  have addr := selected_slot_owner atoms Z jac α intensity d other later slot
  have same : o = T.source := owner.trans addr.1
  have width : d = (T.width:ℝ) := shared.trans (congrArg Subtype.val addr.2.2.1)
  refine ⟨?_,pos.2.1,pos.2.2,?_⟩
  · change base.chart o = base.chart T.source
    rw [same]
  · intro paid
    rw [owner]
    exact ⟨addr.2.2.2.2.1.trans (congrArg (fun u : ℝ ↦ u^2) width),addr.2.2.2.2.2 paid⟩
#print axioms selected_slot_interface

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
