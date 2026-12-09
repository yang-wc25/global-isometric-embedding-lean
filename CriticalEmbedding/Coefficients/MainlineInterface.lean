import CriticalEmbedding.Coefficients.Mainline
import CriticalEmbedding.Coefficients.GlobalPolynomialEndpoint
import CriticalEmbedding.Coefficients.NativeShapePrelude

/-!
# Clean bundled interface for `CriticalEmbedding.Coefficients`

Packages the recurring 15–20 raw positional parameters (`b`, `D`, `raw`, `z`, `m`,
`ρ`, `sf`, `θ`, `d`, `ds`, `g`, `lo`, `hi`, `δ`, `C`, `code`, `f`, `seed`) and
15-deep existential return tuples into compact typed structures:

* `NativeMainlineBundle` — named-field record for `exists_native_mainline`
* `NativeTerminalBundle` — named-field record for `exists_native_terminal`
* `NativeGlobalEndpointBundle` — named-field record for `exists_native_mainline_global_endpoint`
* `NativeCoefficientSetup` (+ `SmoothFields`, `ReferenceContext`, 1-line window `abbrev`s,
  and single-record wrappers `choose_mixed_endpoint` / `elect_uniform_endpoint`)

All existing declarations in `CriticalEmbedding.Coefficients.Mainline`,
`NativeTerminalElection`, and `GlobalPolynomialEndpoint` remain untouched and
re-exported with 100% backward compatibility.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients

open Set Function Bundle Manifold MeasureTheory GlobalEmbedding.Paper
open FlagStarRows FlagStarRows.PolynomialEndpoint FlagStarRows.GlobalPolynomialEndpoint
open Stress Incidence Incidence.OldRows Incidence.MasterGroup Incidence.FundedGraph
  Incidence.FundedInventory Incidence.PhysicalRegister DenseFundedCharacters
  DenseRewrittenFunding Continuation Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow
open scoped Classical Topology ContDiff InnerProductSpace BigOperators
open scoped CriticalEmbedding.Coefficients.NativeShapePrelude

section BundledMainline

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [BoundarylessManifold 𝓘(ℝ, E) M]

/-- Bundled witness returned by `exists_native_mainline`, replacing its
15-deep nested existential quantifier with named fields. -/
structure NativeMainlineBundle (n : ℕ) (E M : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [BoundarylessManifold 𝓘(ℝ, E) M]
    (hd : Module.finrank ℝ E = n)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (U : M → Set M) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) where
  pos : 0 < n
  inventory : NativeInventory 𝓘(ℝ, E) M n pos
  cover : ∀ c, tsupport (inventory.atlas.bump c : M → ℝ) ⊆ U c
  codeMatrix : Matrix (Fin (count n)) (Fin (colors n)) ℝ
  minorsNonzero : CodeMinorsNonzero codeMatrix
  codeSupport : ∀ v, v ≠ 0 → 13 ≤ supportCard (codeMatrix.mulVec v)
  oldLibrary : Set (OldLine n → M → ℝ)
  oldCountable : oldLibrary.Countable
  bankLibrary : Set (Fin 2 → M → ℝ)
  bankCountable : bankLibrary.Countable
  bankCutoffs : BankCutoffLibrary (I := 𝓘(ℝ, E)) bankLibrary
  characters : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n)
  jetParams : Fin (Module.finrank ℝ (FiniteJetParameters inventory.atlas inventory.Inputs)) → ℝ
  rewrittenSeed :
    NativeRewrittenSeed inventory 35 Nmin (fun _ _ => 0) jetParams
      ((Module.finBasis ℝ E).reindex (finCongr hd)) oldLibrary bankLibrary characters
  basicSeed :
    NativeBasicSeed inventory
      (affineGlobalField inventory.atlas (fun _ _ => 0) (inventory.jetCoordinates jetParams))
      ((Module.finBasis ℝ E).reindex (finCongr hd))
  fiber : ∀ region : Set (Fin ((inventory.beforePulse + 1) * colors n) → ℝ), 0 < volume region →
    NativeMainlineFiber inventory Nmin (fun _ _ => 0) jetParams
      ((Module.finBasis ℝ E).reindex (finCongr hd)) g oldLibrary bankLibrary characters
      region lo hi codeMatrix

/-- Clean bundled entry point for the G01–G05 and C01–C05 native mainline election. -/
theorem exists_native_mainline_bundle (hn : nativeBasicRankThreshold ≤ n)
    (hd : Module.finrank ℝ E = n)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (U : M → Set M) (hU : ∀ x, U x ∈ 𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0 < lo) :
    Nonempty (NativeMainlineBundle n E M hd g U Nmin lo hi) := by
  obtain ⟨pos, D, cover, C, hC, supp, old, ho, bank, hb, lib, w, t, seed, basic, fib⟩ :=
    exists_native_mainline hn hd g U hU Nmin lo hi hl
  exact ⟨⟨pos, D, cover, C, hC, supp, old, ho, bank, hb, lib, w, t, seed, basic, fib⟩⟩

end BundledMainline

section BundledContext

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]

/-- Bundled witness returned by `exists_native_terminal`, replacing its
17-deep nested existential quantifier with named fields. -/
structure NativeTerminalBundle (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
    (f : M → ReferenceAmbient n)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))
    (U : M → Set M) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) where
  seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f
  radius : ℝ
  radiusPos : 0 < radius
  pos : 0 < n
  inventory : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos
  cover : ∀ c, tsupport (inventory.atlas.bump c : M → ℝ) ⊆ U c
  codeMatrix : Matrix (Fin (count n)) (Fin (colors n)) ℝ
  minorsNonzero : CodeMinorsNonzero codeMatrix
  codeSupport : ∀ v, v ≠ 0 → 13 ≤ supportCard (codeMatrix.mulVec v)
  oldLibrary : Set (OldLine n → M → ℝ)
  oldCountable : oldLibrary.Countable
  bankLibrary : Set (Fin 2 → M → ℝ)
  bankCountable : bankLibrary.Countable
  bankCutoffs : BankCutoffLibrary (I := 𝓘(ℝ, CriticalEmbedding.E n)) bankLibrary
  characters : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n)
  jetParams : Fin (Module.finrank ℝ (FiniteJetParameters inventory.atlas inventory.Inputs)) → ℝ
  rewrittenSeed :
    let hd : Module.finrank ℝ (CriticalEmbedding.E n) = n := by simp [CriticalEmbedding.E]
    NativeRewrittenSeed inventory 35 Nmin (fun _ _ => 0) jetParams
      ((Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd))
      oldLibrary bankLibrary characters
  basicSeed :
    let hd : Module.finrank ℝ (CriticalEmbedding.E n) = n := by simp [CriticalEmbedding.E]
    NativeBasicSeed inventory
      (affineGlobalField inventory.atlas (fun _ _ => 0) (inventory.jetCoordinates jetParams))
      ((Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd))
  fiber :
    let hd : Module.finrank ℝ (CriticalEmbedding.E n) = n := by simp [CriticalEmbedding.E]
    ∀ region : Set (Fin ((inventory.beforePulse + 1) * colors n) → ℝ), 0 < volume region →
      NativeTerminalFiber inventory seed radius Nmin (fun _ _ => 0) jetParams
        ((Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd))
        g oldLibrary bankLibrary characters region lo hi codeMatrix

/-- Clean bundled entry point for `exists_native_terminal`. -/
theorem exists_native_terminal_bundle (hn : nativeBasicRankThreshold ≤ n)
    (f : M → ReferenceAmbient n)
    (hf : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ReferenceAmbient n) ∞ f)
    (hiF : ∀ x, Injective (mfderiv 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ReferenceAmbient n) f x))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))
    (U : M → Set M) (hU : ∀ x, U x ∈ 𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0 < lo) :
    Nonempty (NativeTerminalBundle n M f g U Nmin lo hi) := by
  obtain ⟨seed, r, hr, pos, D, cover, C, hC, supp, old, ho, bank, hb, lib, w, t, rew, bas, fib⟩ :=
    exists_native_terminal hn f hf hiF g U hU Nmin lo hi hl
  exact ⟨⟨seed, r, hr, pos, D, cover, C, hC, supp, old, ho, bank, hb, lib, w, t, rew, bas, fib⟩⟩

/-- Bundled witness returned by `exists_native_mainline_global_endpoint`,
replacing its 16-deep nested existential quantifier with named fields. -/
structure NativeGlobalEndpointBundle (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
    (f : M → ReferenceAmbient n)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))
    (U : M → Set M) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) where
  pos : 0 < n
  inventory : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos
  cover : ∀ c, tsupport (inventory.atlas.bump c : M → ℝ) ⊆ U c
  seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f
  codeMatrix : Matrix (Fin (count n)) (Fin (colors n)) ℝ
  minorsNonzero : CodeMinorsNonzero codeMatrix
  codeSupport : ∀ v, v ≠ 0 → 13 ≤ supportCard (codeMatrix.mulVec v)
  oldLibrary : Set (OldLine n → M → ℝ)
  oldCountable : oldLibrary.Countable
  bankLibrary : Set (Fin 2 → M → ℝ)
  bankCountable : bankLibrary.Countable
  bankCutoffs : BankCutoffLibrary (I := 𝓘(ℝ, CriticalEmbedding.E n)) bankLibrary
  characters : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n)
  jetParams : Fin (Module.finrank ℝ (FiniteJetParameters inventory.atlas inventory.Inputs)) → ℝ
  rewrittenSeed :
    let hd : Module.finrank ℝ (CriticalEmbedding.E n) = n := by simp [CriticalEmbedding.E]
    NativeRewrittenSeed inventory 35 Nmin (fun _ _ => 0) jetParams
      ((Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd))
      oldLibrary bankLibrary characters
  basicSeed :
    let hd : Module.finrank ℝ (CriticalEmbedding.E n) = n := by simp [CriticalEmbedding.E]
    NativeBasicSeed inventory
      (affineGlobalField inventory.atlas (fun _ _ => 0) (inventory.jetCoordinates jetParams))
      ((Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd))
  fiber :
    let hd : Module.finrank ℝ (CriticalEmbedding.E n) = n := by simp [CriticalEmbedding.E]
    ∀ region : Set (Fin ((inventory.beforePulse + 1) * colors n) → ℝ), 0 < volume region →
      MainlineEndpointFiber inventory seed Nmin (fun _ _ => 0) jetParams
        ((Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd))
        g oldLibrary bankLibrary characters region lo hi codeMatrix

/-- Clean bundled entry point for `exists_native_mainline_global_endpoint`. -/
theorem exists_native_global_endpoint_bundle (f : M → ReferenceAmbient n)
    (hfRef : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ReferenceAmbient n) f x))
    (hn : nativeBasicRankThreshold ≤ n)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))
    (U : M → Set M) (hU : ∀ x, U x ∈ 𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0 < lo) :
    Nonempty (NativeGlobalEndpointBundle n M f g U Nmin lo hi) := by
  obtain ⟨pos, D, cover, seed, C, hC, supp, old, ho, bank, hb, lib, w, t, rew, bas, fib⟩ :=
    exists_native_mainline_global_endpoint f hfRef hinj hn g U hU Nmin lo hi hl
  exact ⟨⟨pos, D, cover, seed, C, hC, supp, old, ho, bank, hb, lib, w, t, rew, bas, fib⟩⟩

/-- Bundles the 17 recurring coefficient-window parameters into a single record. -/
structure NativeCoefficientSetup (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] (pos : 0 < n) where
  basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)
  inventory : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos
  Nmin : Fin 2 → ℕ
  raw : inventory.Inputs → M → ℝ
  z : NativeInteger n pos Nmin
  m : MasterChoices n
  ρ : OldLine n → M → ℝ
  sf : OldLine n → M → ℝ
  θ : Fin 2 → M → ℝ
  d : RetainedSite n (inventory.beforePulse + 1) → M → ℝ
  ds : RetainedSite n (inventory.beforePulse + 1) → M → ℝ
  metric : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)
  lo : ℝ
  hi : ℝ
  δ : ℝ
  C : Matrix (Fin (count n)) (Fin (colors n)) ℝ
  code : Fin ((inventory.beforePulse + 1) * colors n) → ℝ

/-- Bundles a smooth reference immersion and its unit normal seed. -/
structure NativeReferenceContext (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] where
  ref : M → ReferenceAmbient n
  smooth : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ReferenceAmbient n) ∞ ref
  immersive : ∀ x, Injective (mfderiv 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ReferenceAmbient n) ref x)
  seed : UnitReferenceSeed (E := CriticalEmbedding.E n) ref

namespace NativeCoefficientSetup

variable {pos : 0 < n} (S : NativeCoefficientSetup n M pos)

/-- Bundled smoothness hypotheses on the raw scalar fields and cutoffs. -/
structure SmoothFields : Prop where
  raw : ∀ i, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ℝ) ∞ (S.raw i)
  flag : ∀ j, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ℝ) ∞ (S.sf j)
  site : ∀ j, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ℝ) ∞ (S.ds j)
  cut : ∀ j, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ℝ) ∞ (S.d j)


abbrev MainlineWindow : Prop :=
  NativeMainlineWindow S.inventory S.raw S.z S.m S.ρ S.sf S.θ S.d S.ds S.basis
    S.metric S.lo S.hi S.δ S.C S.code

abbrev ExactHeldWindow : Prop :=
  NativeExactHeldWindow S.inventory S.raw S.z S.m S.ρ S.sf S.θ S.d S.ds S.basis
    S.metric S.lo S.hi S.δ S.C S.code

abbrev MainlineGeometry (e κ : ℝ) : Prop :=
  NativeMainlineGeometry S.inventory S.raw S.z S.m S.ρ S.sf S.θ S.d S.ds S.basis
    S.metric S.lo S.hi S.δ S.C S.code e κ

abbrev InstalledMixed (R : NativeReferenceContext n M) (e : ℝ) : Prop :=
  InstalledMixedFrames S.inventory S.raw S.z S.sf S.ds S.basis S.m S.ρ S.θ S.d
    S.lo S.hi S.δ S.C S.code R.seed e

abbrev KernelComparison (e : ℝ) : Prop :=
  KernelTransport.ActualKernelComparison S.basis S.metric S.inventory S.raw S.z S.m S.ρ S.θ
    S.d S.ds S.δ S.C S.code (lo := S.lo) (hi := S.hi) e

abbrev InstalledEndpoint (R : NativeReferenceContext n M) (e : ℝ) : Prop :=
  Installed S.basis S.inventory S.raw S.z S.sf S.ds R.seed S.m S.ρ S.θ S.d S.δ S.C S.code e
    (lo := S.lo) (hi := S.hi)

abbrev EndpointAt (R : NativeReferenceContext n M) (ε : ℝ) :=
  UniformEndpoint S.basis S.inventory S.raw S.z S.sf S.ds R.seed
    S.m S.ρ S.θ S.d S.δ S.C S.code ε (lo := S.lo) (hi := S.hi)

abbrev TerminalWindow (R : NativeReferenceContext n M) (r : ℝ) : Prop :=
  TerminalMixedWindow S.inventory S.raw S.z S.m S.ρ S.sf S.θ S.d S.ds S.basis
    S.metric S.lo S.hi S.δ S.C S.code R.seed r

/-- Single-record wrapper for `PolynomialEndpoint.choose_mixed_endpoint`. -/
theorem choose_mixed_endpoint (hn : 11 ≤ n) (hsm : S.SmoothFields)
    (R : NativeReferenceContext n M) (full : S.MainlineWindow) (upper : ℝ) (hu : 0 < upper) :
    ∃ e ∈ Ioo 0 upper, ∃ κ : ℝ, 0 < κ ∧
      S.MainlineGeometry e κ ∧
      S.InstalledMixed R e ∧
      S.KernelComparison e ∧
      S.InstalledEndpoint R e := by
  obtain ⟨e, he, κ, hκ, geom, _, mixed, kern, inst⟩ :=
    PolynomialEndpoint.choose_mixed_endpoint S.basis S.inventory S.raw S.z S.sf S.ds R.seed
      S.m S.ρ S.θ S.d S.δ S.C S.code S.metric hn hsm.raw hsm.flag hsm.site hsm.cut
      R.smooth R.immersive full upper hu
  exact ⟨e, he, κ, hκ, geom, mixed, kern, inst⟩

/-- Single-record wrapper for `GlobalPolynomialEndpoint.elect_uniform_endpoint`. -/
theorem elect_uniform_endpoint (hn : 11 ≤ n) (hsm : S.SmoothFields)
    (R : NativeReferenceContext n M) (held : S.ExactHeldWindow) :
    ∃ a : ℝ, 0 < a ∧ ∀ ε ∈ Ioc 0 a, Nonempty (S.EndpointAt R ε) :=
  GlobalPolynomialEndpoint.elect_uniform_endpoint S.basis S.inventory S.raw S.z S.sf S.ds R.seed
    S.m S.ρ S.θ S.d S.δ S.C S.code S.metric hn hsm.raw hsm.flag hsm.site hsm.cut
    R.smooth R.immersive held

end NativeCoefficientSetup

end BundledContext

end CriticalEmbedding.Coefficients
