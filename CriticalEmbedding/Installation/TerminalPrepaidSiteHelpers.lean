import CriticalEmbedding.Installation.TerminalAngularEnergy

/-!
# Flat low-parameter helpers for `TerminalPrepaidTemplateColumns` (Stage 1: early raw & per-site steps)

Decomposes the inner `by`-proofs of `earlyRaw` and `perSite` into standalone opaque `theorem`s
taking only the minimal maps and hypotheses each proof actually uses.
-/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms MeasureTheory
open scoped Classical BigOperators ContDiff Topology Matrix.Norms.Elementwise InnerProductSpace TensorProduct Bundle MeasureTheory NNReal ENNReal Manifold

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation _root_.CriticalEmbedding.Endpoint
  CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
  NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
  CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
  GlobalEmbedding.Upgrade SignedPencilScratch CriticalEmbedding.ThirdBatch06 Module

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

section PrepaidSiteHelpers

variable {S : Type} {k : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {F₀ : M → CriticalEmbedding.E (criticalDim n)}
  {amp : ℝ} (upd : NormalMeanChart (n := n) S k F₀ ep amp)

/-- Flat helper for `materials` per slot `t` inside `perSite`:
builds `(made, read, lower, jets)` without any outer `nativePairedMenu` / `bought` context. -/
theorem prepaid_site_materials_step
    {coords : Module.Basis (Fin n) ℝ Model} {d : ℕ}
    {ξ : Model × NativeMarkSource 96 d → StrongDual ℝ Model}
    {anchor : Model × NativeMarkSource 96 d}
    (G : NativeAngularField upd coords (fderiv ℝ upd.row) ξ anchor)
    (body : Set (NativeMarkSource 96 d)) (cb : IsCompact body)
    (law : Measure (NativeMarkSource 96 d)) [law.IsAddHaarMeasure]
    (active : Set Model) (shift : Model → NativeMarkSource 96 d) (a : ℝ)
    (smooth : ContDiffOn ℝ ∞ shift active)
    (maps : ∀ x ∈ active, MapsTo (fun θ => (x, shift x + a • θ)) body G.guard)
    (rowsCol : Model → StrongDual ℝ S)
    (hColEq : ∀ x, rowsCol x = ∫ θ : body, G.unitColumn (x, shift x + a • θ.val) ∂compactMaterialHaar body law)
    (K : Set Model) (ck : IsCompact K) (inK : K ⊆ active)
    (χ : Model → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ) :
    let made := native_compact_affine_ground_menu upd G body cb law active shift a smooth maps K ck inK χ sc cc
    let T₀ := made.choose_spec.choose
    (∃ (buf : NativeMaterialBuffer ((fun p : Model × NativeMarkSource 96 d => (p.1, shift p.1 + a • p.2)) '' (K ×ˢ body)) G.guard)
      (T₁ : CompactGroundParameterMenu (Model × NativeMarkSource 96 d) n),
      buf.compact ∧ T₁.cutoff = χ ∧ (∀ j, T₁.grade j = 0 ∧ ∀ l, T₁.powers j l = 0) ∧
      (∀ p ∈ buf.body, ∀ d' : ℝ, T₁.mark (d', p) = { G.groundMark p with width := d' }) ∧
      (∀ x ∈ K, ∀ θ ∈ body, ∀ d' ∈ Icc (0 : ℝ) 1, (d', (x, shift x + a • θ)) ∈ T₁.parameters) ∧
      ∀ x ∈ K, ∀ d' : ℝ,
        (∫ θ : body, let m := T₁.mark (d', (x, shift x + a • θ.val))
          (nativeGaussianMass m.damping * (1 / 2 : ℝ) * (‖m.realCoeff 0‖ ^ 2 + ‖m.imagCoeff 0‖ ^ 2)) •
            mixedStressCovector upd.stress m.frequency m.frequency ∂compactMaterialHaar body law) =
          ∫ θ : body, G.unitColumn (x, shift x + a • θ.val) ∂compactMaterialHaar body law) ∧
    (∀ x ∈ K, ∀ d' : ℝ,
      (∫ θ : body, let m := T₀.mark (d', (x, shift x + a • θ.val))
        (nativeGaussianMass m.damping * (1 / 2 : ℝ) * (‖m.realCoeff 0‖ ^ 2 + ‖m.imagCoeff 0‖ ^ 2)) •
          mixedStressCovector upd.stress m.frequency m.frequency ∂compactMaterialHaar body law) = rowsCol x) ∧
    (∀ x ∈ K, ∀ θ ∈ body, ∀ d' ∈ Icc (0 : ℝ) 1, ∀ v : Model,
      T₀.dampingFloor * ‖v‖ ^ 2 ≤
        markHessianForm (G.hessian (x, shift x + a • θ)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM v v) ∧
    (∀ x ∈ K, ∀ θ ∈ body, ∀ d' ∈ Icc (0 : ℝ) 1, ∀ (J : ℕ) (ρ : ℝ) (small : ρ ∈ Icc (0 : ℝ) 1) (Y : Set Model),
      let track := (x, shift x + a • θ)
      ForcingJet J oneWidth univ Y (growingPrimaryProfile (T₀.mark (d', track)) T₀.cutoff T₀.coordinate
        T₀.grade T₀.powers false false ρ) (T₀.positionPrice J) ∧
      ∀ cut im : Bool,
        ForcingJet J oneWidth univ Y (growingPrimaryProfile (T₀.mark (d', track)) T₀.cutoff T₀.coordinate
          T₀.grade T₀.powers cut im ρ) (T₀.positionPrice J)) := by
  intro made T₀
  have paid := made.choose_spec.choose_spec
  refine ⟨made, ?_, ?_, ?_⟩
  · intro x hx d'
    rw [hColEq x]
    exact paid.2.2.2.2.2 x hx d'
  · intro x hx θ ht d' hd v
    have coercive := T₀.coercive (d', (x, shift x + a • θ)) (paid.2.2.2.2.1 x hx θ ht d' hd) v
    have onBody := made.choose.includes (show (x, shift x + a • θ) ∈ _ from ⟨(x, θ), ⟨hx, ht⟩, rfl⟩)
    simpa only [paid.2.2.2.1 _ onBody d'] using coercive
  · intro x hx θ ht d' hd J ρ small Y
    exact T₀.paid J small (paid.2.2.2.2.1 x hx θ ht d' hd) Y

/-- Flat helper for `centered` per slot `t`: builds `menu` (exact `CenteredGaussianMenu` equality)
without carrying outer `nativePairedMenu` context. -/
theorem prepaid_site_centered_menu_step
    {coords : Module.Basis (Fin n) ℝ Model} {d : ℕ}
    {ξ : Model × NativeMarkSource 96 d → StrongDual ℝ Model}
    {anchor : Model × NativeMarkSource 96 d}
    (G : NativeAngularField upd coords (fderiv ℝ upd.row) ξ anchor)
    (body : Set (NativeMarkSource 96 d)) (cb : IsCompact body)
    (law : Measure (NativeMarkSource 96 d)) [law.IsAddHaarMeasure]
    (active : Set Model) (openActive : IsOpen active)
    (shift : Model → NativeMarkSource 96 d) (a : ℝ)
    (smooth : ContDiffOn ℝ ∞ shift active)
    (maps : ∀ x ∈ active, MapsTo (fun θ => (x, shift x + a • θ)) body G.guard)
    (K : Set Model) (ck : IsCompact K) (inK : K ⊆ active)
    (χ : Model → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (one : ∀ u : Model, ‖u‖ < 1 → χ u = 1) :
    let made := native_compact_affine_ground_menu upd G body cb law active shift a smooth maps K ck inK χ sc cc
    let T₀ := made.choose_spec.choose
    ∃ P : CenteredGaussianMenu body n, P.size = 1 ∧ P.cutoff = χ ∧
      (∀ j, P.grade j = 0 ∧ ∀ l, P.multi j l = 0) ∧
      ∀ x ∈ K, ∀ (θ : body) (d' : ℝ),
        let m := P.mark θ (d', x)
        let ground := T₀.mark (d', (x, shift x + a • θ.val))
        m.width = d' ∧ m.weight = ground.weight ∧ m.frequency = ground.frequency ∧
          m.damping = ground.damping ∧ m.chirp = ground.chirp ∧
          ∀ i, m.realCoeff i = ground.realCoeff 0 ∧ m.imagCoeff i = ground.imagCoeff 0 := by
  intro made T₀
  have data := made.choose_spec.choose_spec
  let collar := Classical.choice (PrimaryGaussianTransport.exists_nativeMaterialBuffer K active ck openActive inK)
  let A := native_centered_ground_menu body T₀ (collar.extend shift)
    (collar.extend_smooth openActive _ smooth) a (fun u hu => by rw [data.2.1]; exact one u hu)
  refine ⟨A, rfl, data.2.1, data.2.2.1, ?_⟩
  intro x hx θ d' m ground
  have offsetEq : collar.extend shift x = shift x :=
    (collar.extend_germ shift (collar.includes hx)).eq_of_nhds
  have onBody := made.choose.includes (show (x, shift x + a • θ.val) ∈ _ from ⟨(x, θ.val), ⟨hx, θ.property⟩, rfl⟩)
  have original := data.2.2.2.1 _ onBody d'
  have read : m = ground := by
    change { T₀.mark (d', (x, collar.extend shift x + a • θ.val)) with width := d' } =
      T₀.mark (d', (x, shift x + a • θ.val))
    rw [offsetEq]
    change { T₀.mark (d', (x, shift x + a • θ.val)) with width := d' } =
      T₀.mark (d', (x, shift x + a • θ.val))
    rw [original]
  refine ⟨rfl, congrArg (fun m => m.weight) read, congrArg (fun m => m.frequency) read,
    congrArg (fun m => m.damping) read, congrArg (fun m => m.chirp) read, ?_⟩
  intro i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  exact ⟨congrArg (fun m => m.realCoeff 0) read, congrArg (fun m => m.imagCoeff 0) read⟩

/-- Flat helper for the radial quadrature `receipt` inside `perSite`:
takes only `(G, body, law, shift, K, rad, a, mapsAt, rowsCol, hColEq)`. -/
theorem prepaid_site_radial_receipt_step
    {coords : Module.Basis (Fin n) ℝ Model} {d : ℕ}
    {ξ : Model × NativeMarkSource 96 d → StrongDual ℝ Model}
    {anchor : Model × NativeMarkSource 96 d}
    (G : NativeAngularField upd coords (fderiv ℝ upd.row) ξ anchor)
    (body : Set (NativeMarkSource 96 d)) (cb : IsCompact body)
    (law : Measure (NativeMarkSource 96 d)) [law.IsAddHaarMeasure]
    (shift : Model → NativeMarkSource 96 d)
    (K : Set Model) (ck : IsCompact K) (hContShift : ContinuousOn shift K)
    (rad a : ℝ) (ha : 0 < a) (har : a ≤ rad)
    (mapsAt : ∀ x ∈ K, ∀ r ∈ Icc (0 : ℝ) rad, ∀ θ ∈ body, (x, shift x + r • θ) ∈ G.guard)
    (rowsCol : Model → StrongDual ℝ S)
    (hColEq : ∀ x, rowsCol x = ∫ θ : body, G.unitColumn (x, shift x + a • θ.val) ∂compactMaterialHaar body law) :
    let ν := compactMaterialHaar body law
    ∃ F : Model → body → StrongDual ℝ S,
      F = (fun x (θ : body) => G.unitColumn (x, shift x + a • θ.val)) ∧ ∃ L > 0,
        (∀ x ∈ K, ∀ b ∈ Icc (0 : ℝ) rad, ∀ θ : body,
          let sample := fun u : body => G.unitColumn (x, shift x + b • u.val)
          ‖ν.real univ • sample θ - ∫ u, sample u ∂ν‖ ≤ (2 * L * b) * ν.real univ) ∧
        ∀ x ∈ K, ∀ θ : body, ‖ν.real univ • F x θ - rowsCol x‖ ≤ (2 * L * a) * ν.real univ := by
  intro ν
  have ticket := native_radial_column_quadrature G.unitColumn G.guard G.isOpen_guard
    G.unitColumn_smooth K ck body cb law shift hContShift rad mapsAt
  refine ⟨fun x (θ : body) => G.unitColumn (x, shift x + a • θ.val), rfl,
    ticket.choose, ticket.choose_spec.1, ticket.choose_spec.2, ?_⟩
  intro x hx θ
  rw [hColEq x]
  exact ticket.choose_spec.2 x hx a ⟨ha.le, har⟩ θ

/-- Flat helper for `pointSigns` inside `perSite`:
turns a positive stress-covector witness into positive `unitColumn` sign on all of `body t`. -/
theorem prepaid_site_point_sign_step
    {T : Type*} {coords : Module.Basis (Fin n) ℝ Model}
    {jg : S ≃ₗ[ℝ] SymmetricSquare Model} (sameStress : upd.stress = jg)
    {d : T → ℕ} {body : ∀ t, Set (NativeMarkSource 96 (d t))}
    {ξ : ∀ t, Model × NativeMarkSource 96 (d t) → StrongDual ℝ Model}
    {anchor : ∀ t, Model × NativeMarkSource 96 (d t)}
    (G : ∀ t, NativeAngularField upd coords (fderiv ℝ upd.row) (ξ t) (anchor t))
    (shift : ∀ t, Model → NativeMarkSource 96 (d t))
    (a : ℝ) (x : Model) (v : (upd.row x).ker) (t : T)
    (hmaps : ∀ θ ∈ body t, (x, shift t x + a • θ) ∈ (G t).guard)
    (hsight : ∀ θ ∈ body t, 0 < mixedStressCovector jg (ξ t (x, shift t x + a • θ))
      (ξ t (x, shift t x + a • θ)) v) :
    ∀ θ : body t, 0 < (G t).unitColumn (x, shift t x + a • θ.val) v := by
  intro θ
  let p := (x, shift t x + a • θ.val)
  have inside := hmaps θ.val θ.property
  have seen : 0 < mixedStressCovector upd.stress (ξ t p) (ξ t p) v := by
    rw [sameStress]; exact hsight θ.val θ.property
  have energy := native_angular_ground_energy_pos upd (G t) p inside
  have mass0 := nativeGaussianMass_pos _ ((G t).damping_definite (EuclideanSpace.equiv (Fin n) ℝ) inside)
  change 0 < ((G t).gaussianMass p * (1 / 2 : ℝ) * upd.groundEnergy x (ξ t p) ((G t).right p 0) ((G t).right p 1)) *
    mixedStressCovector upd.stress (ξ t p) (ξ t p) v
  exact mul_pos (mul_pos (mul_pos mass0 (by norm_num)) energy) seen

#print axioms prepaid_site_materials_step
#print axioms prepaid_site_centered_menu_step
#print axioms prepaid_site_radial_receipt_step
#print axioms prepaid_site_point_sign_step

end PrepaidSiteHelpers

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
