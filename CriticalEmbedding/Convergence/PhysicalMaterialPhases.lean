import CriticalEmbedding.Convergence.Smoothing.MaterialPhaseExtension
import CriticalEmbedding.Convergence.PhysicalMixedChartSources

/-!
# One smooth material phase for every physical letter

A letter starts with its actual scalar phase on an open source chart and
a compact body in that chart. A buffered cutoff extends that same scalar
to the manifold. The extension agrees on an open neighborhood of the
body, so every native derivative there is unchanged. No price for a late
extension is substituted for an earlier source price.

The construction is independent for each letter and does not require a
finite ambient label type. Every integer word uses its original finite
support. Its two chart readings are restrictions of one global scalar,
and its original local carrier is unchanged wherever its letters have
the stated physical bodies. Empty bodies are allowed throughout.
-/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence
open Smoothing Endpoint Installation Correction.Phase1 Correction.IntegerCarriers

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IR" => 𝓘(ℝ,ℝ)

namespace MaterialPhaseExtension
variable {«D» : LocalMaterialPhase n M} (P : MaterialPhaseExtension «D»)

/-- A finite slow table is restricted to the produced buffer, with
exactly its old sampling set and exactly its old numerical price. -/
theorem preserves_forcingJet {N : ℕ} {ell : {t : ℝ // 0 < t}} {Z : Set X} {C : ℝ}
    (sample : Z ⊆ «D».body) (old : ForcingJet N ell «D».domain Z «D».phase C) :
    ForcingJet N ell P.buffer Z (P.phase ∘ («D».chart.symm : X → M)) C := by
  have restricted : ForcingJet N ell P.buffer Z «D».phase C :=
    ⟨old.smooth.mono P.domainIn,old.budget.1.mono P.domainIn,
      old.budget.2.1,old.budget.2.2⟩
  exact restricted.congr P.openBuffer (sample.trans P.bodyIn) P.agrees

theorem observed_character_germ (e : OpenPartialHomeomorph M X) {z : X} (hz : z ∈ e.target)
    (hit : e.symm z ∈ «D».chart.source) (body : «D».chart (e.symm z) ∈ «D».body) («λ» : ℝ) :
    (fun y ↦ Complex.exp (Complex.I*((«D».phase («D».chart (e.symm y))/«λ»:ℝ):ℂ))) =ᶠ[𝓝 z]
      (fun y ↦ Complex.exp (Complex.I*((P.phase (e.symm y)/«λ»:ℝ):ℂ))) := by
  filter_upwards [P.observed_germ e hz hit body] with y hy
  exact congrArg (fun a : ℝ ↦ Complex.exp (Complex.I*((a/«λ»:ℝ):ℂ))) hy

end MaterialPhaseExtension

section Letters
variable {κ : Type*} [DecidableEq κ]
local notation "Row" => κ →₀ ℤ

/-- Infinitely many possible labels cause no compactness requirement on
their union. Each actual letter receives its own compact extension. -/
theorem exists_material_phase_family («D» : κ → LocalMaterialPhase n M) :
    ∃ Φ : κ → M → ℝ,
      (∀ l, ContMDiff IM IR ∞ (Φ l) ∧ HasCompactSupport (Φ l)) ∧
      ∀ l z, z ∈ («D» l).body → («D» l).phase =ᶠ[𝓝 z] Φ l ∘ ((«D» l).chart.symm : X → M) := by
  let P := fun l ↦ extendMaterialPhase («D» l)
  exact ⟨fun l ↦ (P l).phase,fun l ↦ ⟨(P l).smooth,(P l).compact⟩,
    fun l z hz ↦ (P l).body_germ hz⟩

private theorem finite_material_germs {Z : Type*} {L : Filter Z} (I : Finset κ)
    (f g : κ → Z → ℝ) (same : ∀ l ∈ I, f l =ᶠ[L] g l) :
    ∀ᶠ z in L, ∀ l ∈ I, f l z = g l z := by
  classical
  revert same
  induction I using Finset.induction_on with
  | empty =>
      intro _
      exact Eventually.of_forall fun _ _ h ↦ False.elim (Finset.notMem_empty _ h)
  | @insert l I hl ih =>
      intro same
      have first := same l (Finset.mem_insert_self _ _)
      have rest := ih (fun k hk ↦ same k (Finset.mem_insert_of_mem hk))
      filter_upwards [first,rest] with z hz hzI
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hz
      · exact hzI k hk

/-- The carrier uses the finite support of the original integer label.
The wavelength, multiplicity and negative powers are all left intact. -/
theorem materialIntegerPhase_germ_of_local_phases (m : Row)
    (φ ψ : κ → X → ℝ) («λ» : κ → ℝ) {z : X}
    (same : ∀ l ∈ m.support, φ l =ᶠ[𝓝 z] ψ l) :
    materialIntegerPhase m φ «λ» =ᶠ[𝓝 z] materialIntegerPhase m ψ «λ» := by
  filter_upwards [finite_material_germs m.support φ ψ same] with y hy
  change (∏ l ∈ m.support, Complex.exp (Complex.I*((φ l y/«λ» l:ℝ):ℂ))^(m l)) =
    ∏ l ∈ m.support, Complex.exp (Complex.I*((ψ l y/«λ» l:ℝ):ℂ))^(m l)
  exact Finset.prod_congr rfl fun l hl ↦
    congrArg (fun a : ℝ ↦ Complex.exp (Complex.I*((a/«λ» l:ℝ):ℂ))^(m l)) (hy l hl)

/-- The full word retains all native jets on a simultaneous physical
letter window. Its support may be empty, in which case the carrier is one. -/
theorem materialIntegerPhase_jets_of_local_phases (m : Row)
    (φ ψ : κ → X → ℝ) («λ» : κ → ℝ) {z : X}
    (same : ∀ l ∈ m.support, φ l =ᶠ[𝓝 z] ψ l) (k : ℕ) :
    iteratedFDeriv ℝ k (materialIntegerPhase m φ «λ») z =
      iteratedFDeriv ℝ k (materialIntegerPhase m ψ «λ») z :=
  ((materialIntegerPhase_germ_of_local_phases m φ ψ «λ» same).iteratedFDeriv ℝ k).eq_of_nhds

theorem materialIntegerPhase_observed_extension («D» : κ → LocalMaterialPhase n M)
    (P : ∀ l, MaterialPhaseExtension («D» l)) (m : Row) («λ» : κ → ℝ)
    (e : OpenPartialHomeomorph M X) {z : X} (hz : z ∈ e.target)
    (letterBody : ∀ l ∈ m.support,
      e.symm z ∈ («D» l).chart.source ∧ («D» l).chart (e.symm z) ∈ («D» l).body) :
    materialIntegerPhase m (fun l y ↦ («D» l).phase ((«D» l).chart (e.symm y))) «λ» =ᶠ[𝓝 z]
      materialIntegerPhase m (fun l y ↦ (P l).phase (e.symm y)) «λ» := by
  apply materialIntegerPhase_germ_of_local_phases
  intro l hl
  exact (P l).observed_germ e hz (letterBody l hl).1 (letterBody l hl).2

/-- Modulating the same envelopes after globalization gives the same
actual two local positions as a germ. No field is reselected here. -/
theorem integerModulatedPositions_of_phase_extension («D» : κ → LocalMaterialPhase n M)
    (P : ∀ l, MaterialPhaseExtension («D» l)) (m : Row) («λ» : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (R I : X → Y) {z : X} (hz : z ∈ e.target)
    (letterBody : ∀ l ∈ m.support,
      e.symm z ∈ («D» l).chart.source ∧ («D» l).chart (e.symm z) ∈ («D» l).body) :
    let old := materialIntegerPhase m (fun l y ↦ («D» l).phase ((«D» l).chart (e.symm y))) «λ»
    let new := materialIntegerPhase m (fun l y ↦ (P l).phase (e.symm y)) «λ»
    (integerModulatedPositions old R I).1 =ᶠ[𝓝 z] (integerModulatedPositions new R I).1 ∧
      (integerModulatedPositions old R I).2 =ᶠ[𝓝 z] (integerModulatedPositions new R I).2 := by
  intro old new
  have same := materialIntegerPhase_observed_extension «D» P m «λ» e hz letterBody
  constructor
  · filter_upwards [same] with y hy
    simp only [integerModulatedPositions]
    congr 1; funext i; dsimp only [old, new]; rw [hy]
  · filter_upwards [same] with y hy
    simp only [integerModulatedPositions]
    congr 1; funext i; dsimp only [old, new]; rw [hy]

theorem integerModulatedPositions_extension_jets («D» : κ → LocalMaterialPhase n M)
    (P : ∀ l, MaterialPhaseExtension («D» l)) (m : Row) («λ» : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (R I : X → Y) {z : X} (hz : z ∈ e.target)
    (letterBody : ∀ l ∈ m.support,
      e.symm z ∈ («D» l).chart.source ∧ («D» l).chart (e.symm z) ∈ («D» l).body) (k : ℕ) :
    let old := materialIntegerPhase m (fun l y ↦ («D» l).phase ((«D» l).chart (e.symm y))) «λ»
    let new := materialIntegerPhase m (fun l y ↦ (P l).phase (e.symm y)) «λ»
    iteratedFDeriv ℝ k (integerModulatedPositions old R I).1 z =
        iteratedFDeriv ℝ k (integerModulatedPositions new R I).1 z ∧
      iteratedFDeriv ℝ k (integerModulatedPositions old R I).2 z =
        iteratedFDeriv ℝ k (integerModulatedPositions new R I).2 z := by
  intro old new
  have same := integerModulatedPositions_of_phase_extension «D» P m «λ» e R I hz letterBody
  exact ⟨(same.1.iteratedFDeriv ℝ k).eq_of_nhds,(same.2.iteratedFDeriv ℝ k).eq_of_nhds⟩

/-- If the actual envelopes are supported in the original letter bodies,
globalizing the phases leaves both entire modulated positions unchanged.
Outside those envelopes the two products are both zero. -/
theorem integerModulatedPositions_unchanged_after_extension
    («D» : κ → LocalMaterialPhase n M) (P : ∀ l, MaterialPhaseExtension («D» l))
    (m : Row) («λ» : κ → ℝ) (e : OpenPartialHomeomorph M X) (R I : X → Y)
    (inChart : tsupport R ∪ tsupport I ⊆ e.target)
    (letterBody : ∀ z ∈ tsupport R ∪ tsupport I, ∀ l ∈ m.support,
      e.symm z ∈ («D» l).chart.source ∧ («D» l).chart (e.symm z) ∈ («D» l).body) :
    let old := materialIntegerPhase m (fun l y ↦ («D» l).phase ((«D» l).chart (e.symm y))) «λ»
    let new := materialIntegerPhase m (fun l y ↦ (P l).phase (e.symm y)) «λ»
    (integerModulatedPositions old R I).1 = (integerModulatedPositions new R I).1 ∧
      (integerModulatedPositions old R I).2 = (integerModulatedPositions new R I).2 := by
  intro old new
  have point (z : X) :
      (integerModulatedPositions old R I).1 z = (integerModulatedPositions new R I).1 z ∧
        (integerModulatedPositions old R I).2 z = (integerModulatedPositions new R I).2 z := by
    by_cases active : z ∈ tsupport R ∪ tsupport I
    · have same : old z = new z :=
        (materialIntegerPhase_observed_extension «D» P m «λ» e (inChart active)
          (letterBody z active)).eq_of_nhds
      constructor <;> simp only [integerModulatedPositions,same]
    · have zeroR : R z = 0 := by
        by_contra bad
        exact active (Or.inl (subset_closure bad))
      have zeroI : I z = 0 := by
        by_contra bad
        exact active (Or.inr (subset_closure bad))
      constructor <;> simp [integerModulatedPositions,zeroR,zeroI]
  exact ⟨funext fun z ↦ (point z).1,funext fun z ↦ (point z).2⟩

/-- The same physical zero placement therefore produces the same global
real and imaginary fields, with the original source chart and domain. -/
theorem integerReturnPlace_unchanged_after_phase_extension
    («D» : κ → LocalMaterialPhase n M) (P : ∀ l, MaterialPhaseExtension («D» l))
    (m : Row) («λ» : κ → ℝ) (e : OpenPartialHomeomorph M X) (Ω : Set X) (R I : X → Y)
    (inChart : tsupport R ∪ tsupport I ⊆ e.target)
    (letterBody : ∀ z ∈ tsupport R ∪ tsupport I, ∀ l ∈ m.support,
      e.symm z ∈ («D» l).chart.source ∧ («D» l).chart (e.symm z) ∈ («D» l).body) :
    let old := materialIntegerPhase m (fun l y ↦ («D» l).phase ((«D» l).chart (e.symm y))) «λ»
    let new := materialIntegerPhase m (fun l y ↦ (P l).phase (e.symm y)) «λ»
    integerReturnPlace e Ω (integerModulatedPositions old R I).1 =
        integerReturnPlace e Ω (integerModulatedPositions new R I).1 ∧
      integerReturnPlace e Ω (integerModulatedPositions old R I).2 =
        integerReturnPlace e Ω (integerModulatedPositions new R I).2 := by
  intro old new
  have same := integerModulatedPositions_unchanged_after_extension «D» P m «λ» e R I inChart letterBody
  exact ⟨congrArg (integerReturnPlace e Ω) same.1,congrArg (integerReturnPlace e Ω) same.2⟩

end Letters

section SiteSection
variable {κ «ι» : Type*} [DecidableEq κ]
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M

/-- Extend each original physical letter once and pull that one scalar
back through all of the actual observation charts. -/
def mixedSiteWithLocalMaterialPhases (L : Site) («D» : κ → LocalMaterialPhase n M)
    («λ» : κ → ℝ) : Site :=
  L.withMaterialPhases (fun l ↦ (extendMaterialPhase («D» l)).phase) «λ»

theorem mixedSiteWithLocalMaterialPhases_same_data (L : Site) («D» : κ → LocalMaterialPhase n M)
    («λ» : κ → ℝ) :
    let P := mixedSiteWithLocalMaterialPhases L «D» «λ»
    P.atlas = L.atlas ∧ P.center = L.center ∧ P.scale = L.scale ∧
      P.reference = L.reference ∧ P.demand = L.demand ∧ P.amplitude = L.amplitude ∧
      P.slope = L.slope ∧ P.exponent = L.exponent ∧ P.window = L.window := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem mixedSiteWithLocalMaterialPhases_agreement (L : Site) («D» : κ → LocalMaterialPhase n M)
    («λ» : κ → ℝ) (U : Weight) {a b : «ι»} {z : X} (hz : z ∈ (L.chart a).target)
    (hit : (L.chart a).symm z ∈ (L.chart b).source) :
    U.materialAgreement (mixedSiteWithLocalMaterialPhases L «D» «λ») a b z :=
  U.materialAgreement_of_pullback L (fun l ↦ (extendMaterialPhase («D» l)).phase) «λ» hz hit

theorem mixedSiteWithLocalMaterialPhases_native_germ (L : Site) («D» : κ → LocalMaterialPhase n M)
    («λ» : κ → ℝ) (b : «ι») (l : κ) {z : X} (hz : z ∈ (L.chart b).target)
    (hit : (L.chart b).symm z ∈ («D» l).chart.source)
    (body : («D» l).chart ((L.chart b).symm z) ∈ («D» l).body) :
    (fun y ↦ («D» l).phase ((«D» l).chart ((L.chart b).symm y))) =ᶠ[𝓝 z]
      (mixedSiteWithLocalMaterialPhases L «D» «λ»).phase b l :=
  (extendMaterialPhase («D» l)).observed_germ (L.chart b) hz hit body

/-- The coordinate transition applies to the complete signed Gram table
of the same fields. Both tangent arguments are transformed. -/
theorem material_extended_Gram_chart_transition (L : Site) («D» : κ → LocalMaterialPhase n M)
    («λ» : κ → ℝ) (U V : Weight) (a b : «ι») (z u v : X)
    (hz : z ∈ (L.chart a).target) (hit : (L.chart a).symm z ∈ (L.chart b).source) :
    let P := mixedSiteWithLocalMaterialPhases L «D» «λ»
    let R := (P.chart b : M → X) ∘ ((P.chart a).symm : X → M)
    physicalGramCoefficients (U.carriers (P.phase a) (P.wavelength a))
        (V.carriers (P.phase a) (P.wavelength a)) (P.chart a) z u v =
      physicalGramCoefficients (U.carriers (P.phase b) (P.wavelength b))
        (V.carriers (P.phase b) (P.wavelength b)) (P.chart b) (R z)
        (fderiv ℝ R z u) (fderiv ℝ R z v) := by
  intro P R
  exact materialGram_chart_transition U V P a b z u v hz hit
    (mixedSiteWithLocalMaterialPhases_agreement L «D» «λ» U hz hit)
    (mixedSiteWithLocalMaterialPhases_agreement L «D» «λ» V hz hit)

variable {S V : Type*} {q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The first source dual is built from the actual lower fields. All
observer identities now follow from the compactly extended material
scalars; a separate compatibility witness is not an input. -/
theorem mixed_material_extension_folded_readings
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (L : Site) («D» : κ → LocalMaterialPhase n M)
    («λ» : κ → ℝ) (W : MixedIntegerWord κ «ι» S V n q)
    (U B C : Weight) (i : Fin 3) (mask : X → ℝ)
    (inside : W.domain ⊆ (L.chart W.source).target) :
    let P := mixedSiteWithLocalMaterialPhases L «D» «λ»
    let word := W.withFoldedSource j P U B C i mask
    ∀ b, word.reads j (P.chart word.source) (P.chart b) mask (P.forcing U B C i b) := by
  intro P word b
  exact W.withFoldedSource_reads j L (fun l ↦ (extendMaterialPhase («D» l)).phase)
    «λ» U B C i mask inside b

end SiteSection

section FinitePalette
variable {κ «ι» : Type*} [DecidableEq κ]
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- Unused letters are assigned the zero scalar. They need no source
chart, a convention which also works on the empty manifold. -/
def optionalMaterialPhase («D» : Option (LocalMaterialPhase n M)) : M → ℝ :=
  match «D» with
  | none => 0
  | some d => (extendMaterialPhase d).phase

theorem optionalMaterialPhase_smooth («D» : Option (LocalMaterialPhase n M)) :
    ContMDiff IM IR ∞ (optionalMaterialPhase «D») := by
  cases «D» with
  | none => exact contMDiff_const
  | some d => exact (extendMaterialPhase d).smooth

theorem optionalMaterialPhase_compact («D» : Option (LocalMaterialPhase n M)) :
    HasCompactSupport (optionalMaterialPhase «D») := by
  cases «D» with
  | none =>
      change IsCompact (tsupport (0 : M → ℝ))
      simpa only [tsupport_zero] using (isCompact_empty : IsCompact (∅ : Set M))
  | some d => exact (extendMaterialPhase d).compact

theorem optionalMaterialPhase_native_germ {«D» : Option (LocalMaterialPhase n M)}
    {d : LocalMaterialPhase n M} (selected : «D» = some d) {z : X} (hz : z ∈ d.body) :
    d.phase =ᶠ[𝓝 z] optionalMaterialPhase «D» ∘ (d.chart.symm : X → M) := by
  rw [selected]
  exact (extendMaterialPhase d).body_germ hz

theorem optionalMaterialPhase_observed_germ {«D» : Option (LocalMaterialPhase n M)}
    {d : LocalMaterialPhase n M} (selected : «D» = some d) (e : OpenPartialHomeomorph M X)
    {z : X} (hz : z ∈ e.target) (hit : e.symm z ∈ d.chart.source)
    (body : d.chart (e.symm z) ∈ d.body) :
    (fun y ↦ d.phase (d.chart (e.symm y))) =ᶠ[𝓝 z]
      optionalMaterialPhase «D» ∘ (e.symm : X → M) := by
  rw [selected]
  exact (extendMaterialPhase d).observed_germ e hz hit body

/-- A finite original material list is embedded in the fixed label type.
No chart is requested for a letter outside that actual list. -/
def finiteMaterialPhaseData (P : Finset κ) («D» : (l : κ) → l ∈ P → LocalMaterialPhase n M)
    (l : κ) : Option (LocalMaterialPhase n M) :=
  if h : l ∈ P then some («D» l h) else none

theorem finiteMaterialPhaseData_present (P : Finset κ)
    («D» : (l : κ) → l ∈ P → LocalMaterialPhase n M) {l : κ} (hl : l ∈ P) :
    finiteMaterialPhaseData P «D» l = some («D» l hl) := by
  simp only [finiteMaterialPhaseData,dif_pos hl]

theorem finiteMaterialPhaseData_absent (P : Finset κ)
    («D» : (l : κ) → l ∈ P → LocalMaterialPhase n M) {l : κ} (hl : l ∉ P) :
    finiteMaterialPhaseData P «D» l = none := by
  simp only [finiteMaterialPhaseData,dif_neg hl]

def finiteMaterialPhases (P : Finset κ) («D» : (l : κ) → l ∈ P → LocalMaterialPhase n M) :
    κ → M → ℝ := fun l ↦ optionalMaterialPhase (finiteMaterialPhaseData P «D» l)

theorem finiteMaterialPhases_smooth (P : Finset κ)
    («D» : (l : κ) → l ∈ P → LocalMaterialPhase n M) (l : κ) :
    ContMDiff IM IR ∞ (finiteMaterialPhases P «D» l) :=
  optionalMaterialPhase_smooth _

theorem finiteMaterialPhases_compact (P : Finset κ)
    («D» : (l : κ) → l ∈ P → LocalMaterialPhase n M) (l : κ) :
    HasCompactSupport (finiteMaterialPhases P «D» l) :=
  optionalMaterialPhase_compact _

theorem finiteMaterialPhases_zero (P : Finset κ)
    («D» : (l : κ) → l ∈ P → LocalMaterialPhase n M) {l : κ} (hl : l ∉ P) :
    finiteMaterialPhases P «D» l = 0 := by
  unfold finiteMaterialPhases
  rw [finiteMaterialPhaseData_absent P «D» hl]
  rfl

theorem finiteMaterialPhases_native_germ (P : Finset κ)
    («D» : (l : κ) → l ∈ P → LocalMaterialPhase n M) (l : κ) (hl : l ∈ P)
    {z : X} (hz : z ∈ («D» l hl).body) :
    («D» l hl).phase =ᶠ[𝓝 z] finiteMaterialPhases P «D» l ∘ ((«D» l hl).chart.symm : X → M) :=
  optionalMaterialPhase_native_germ (finiteMaterialPhaseData_present P «D» hl) hz

/-- This quantifier order fixes the label type independently of the
number of cells or active modes chosen later. The empty list costs no
choice of a point or chart of the manifold. -/
theorem exists_phases_for_finite_palette (P : Finset κ)
    («D» : (l : κ) → l ∈ P → LocalMaterialPhase n M) :
    ∃ Φ : κ → M → ℝ,
      (∀ l, ContMDiff IM IR ∞ (Φ l) ∧ HasCompactSupport (Φ l)) ∧
      (∀ l, l ∉ P → Φ l = 0) ∧
      ∀ l (hl : l ∈ P) z, z ∈ («D» l hl).body →
        («D» l hl).phase =ᶠ[𝓝 z] Φ l ∘ ((«D» l hl).chart.symm : X → M) := by
  exact ⟨finiteMaterialPhases P «D»,
    fun l ↦ ⟨finiteMaterialPhases_smooth P «D» l,finiteMaterialPhases_compact P «D» l⟩,
    fun l hl ↦ finiteMaterialPhases_zero P «D» hl,
    fun l hl z hz ↦ finiteMaterialPhases_native_germ P «D» l hl hz⟩

def mixedSiteWithFiniteMaterialPhases (L : Site) (P : Finset κ)
    («D» : (l : κ) → l ∈ P → LocalMaterialPhase n M) («λ» : κ → ℝ) : Site :=
  L.withMaterialPhases (finiteMaterialPhases P «D») «λ»

theorem mixedSiteWithFiniteMaterialPhases_agreement (L : Site) (P : Finset κ)
    («D» : (l : κ) → l ∈ P → LocalMaterialPhase n M) («λ» : κ → ℝ) (U : Weight)
    {a b : «ι»} {z : X} (hz : z ∈ (L.chart a).target)
    (hit : (L.chart a).symm z ∈ (L.chart b).source) :
    U.materialAgreement (mixedSiteWithFiniteMaterialPhases L P «D» «λ») a b z :=
  U.materialAgreement_of_pullback L (finiteMaterialPhases P «D») «λ» hz hit

theorem finiteMaterialPhases_word_germ (P : Finset κ)
    («D» : (l : κ) → l ∈ P → LocalMaterialPhase n M) (m : κ →₀ ℤ)
    (labels : m.support ⊆ P) («λ» : κ → ℝ) (φ : κ → X → ℝ)
    (e : OpenPartialHomeomorph M X) {z : X} (hz : z ∈ e.target)
    (localPhase : ∀ l (hl : l ∈ m.support),
      φ l = fun y ↦ («D» l (labels hl)).phase ((«D» l (labels hl)).chart (e.symm y)))
    (letterBody : ∀ l (hl : l ∈ m.support),
      e.symm z ∈ («D» l (labels hl)).chart.source ∧
        («D» l (labels hl)).chart (e.symm z) ∈ («D» l (labels hl)).body) :
    materialIntegerPhase m φ «λ» =ᶠ[𝓝 z]
      materialIntegerPhase m (fun l y ↦ finiteMaterialPhases P «D» l (e.symm y)) «λ» := by
  apply materialIntegerPhase_germ_of_local_phases
  intro l hl
  rw [localPhase l hl]
  exact optionalMaterialPhase_observed_germ (finiteMaterialPhaseData_present P «D» (labels hl))
    e hz (letterBody l hl).1 (letterBody l hl).2

theorem finiteMaterialPhases_word_jets (P : Finset κ)
    («D» : (l : κ) → l ∈ P → LocalMaterialPhase n M) (m : κ →₀ ℤ)
    (labels : m.support ⊆ P) («λ» : κ → ℝ) (φ : κ → X → ℝ)
    (e : OpenPartialHomeomorph M X) {z : X} (hz : z ∈ e.target)
    (localPhase : ∀ l (hl : l ∈ m.support),
      φ l = fun y ↦ («D» l (labels hl)).phase ((«D» l (labels hl)).chart (e.symm y)))
    (letterBody : ∀ l (hl : l ∈ m.support),
      e.symm z ∈ («D» l (labels hl)).chart.source ∧
        («D» l (labels hl)).chart (e.symm z) ∈ («D» l (labels hl)).body) (k : ℕ) :
    iteratedFDeriv ℝ k (materialIntegerPhase m φ «λ») z =
      iteratedFDeriv ℝ k
        (materialIntegerPhase m (fun l y ↦ finiteMaterialPhases P «D» l (e.symm y)) «λ») z :=
  ((finiteMaterialPhases_word_germ P «D» m labels «λ» φ e hz localPhase letterBody).iteratedFDeriv ℝ k).eq_of_nhds

end FinitePalette

#print axioms exists_material_scalar_extension
#print axioms MaterialPhaseExtension.preserves_forcingJet
#print axioms MaterialPhaseExtension.observed_jets
#print axioms materialIntegerPhase_observed_extension
#print axioms integerModulatedPositions_extension_jets
#print axioms integerReturnPlace_unchanged_after_phase_extension
#print axioms mixed_material_extension_folded_readings
#print axioms exists_phases_for_finite_palette
#print axioms finiteMaterialPhases_word_jets

end CriticalEmbedding.Convergence
end
