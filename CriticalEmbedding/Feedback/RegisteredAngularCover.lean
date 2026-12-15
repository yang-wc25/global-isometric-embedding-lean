import CriticalEmbedding.Feedback.RegisteredMeasuredSheetCover
import CriticalEmbedding.Endpoint.NativeMeanColumnMaterial

/-! The compact Haar law is not discretized. Its constant sheet density is
kept inside the exact law used by the physical mean solver. All derivatives
are taken on the smooth two-polarization expression, never on the branch
that encodes it in a single real mark. -/

noncomputable section
open Set Function Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology InnerProductSpace ENNReal NNReal
namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Convergence.Smoothing
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {n k : ℕ} {M : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)}
  {σ : ℝ} (R : NormalMeanChart S k F e σ)


local notation "X" => E n
variable (N : NormalMeanChart S k F e σ)
  {basis : Module.Basis (Fin n) ℝ X}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
  {body : Set P}

section Column
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  {ξ : X × W → StrongDual ℝ X} {anchor : X × W}

def registeredAngularMark
    {basis : Module.Basis (Fin n) ℝ X} {ξ : X × W → StrongDual ℝ X} {anchor : X × W}
    (G : NativeAngularField (Z:=W) N basis (fderiv ℝ N.row) ξ anchor)
    (shift : X → W) (read : P →L[ℝ] W) (ρ : ℝ)
    (z : X) (θ : body) : MeanAngularMark n :=
  let pt := (z, shift z + ρ • read θ.val)
  R.complexColumnMark z (ξ pt) (G.right pt 0) (G.right pt 1) (G.gaussianMass pt)

theorem registered_angular_column
    {basis : Module.Basis (Fin n) ℝ X} {ξ : X × W → StrongDual ℝ X} {anchor : X × W}
    (same : N.stress = R.stress)
    (ground : ∀ z ∈ R.domain, N.groundVector z = R.groundVector z)
    (compact : IsCompact body) (law : Measure body) [IsFiniteMeasure law]
    (G : NativeAngularField (Z:=W) N basis (fderiv ℝ N.row) ξ anchor)
    (shift : X → W) (read : P →L[ℝ] W) (ρ : ℝ)
    (reg : ContDiffOn ℝ ∞ shift R.domain)
    (inside : ∀ z ∈ R.domain, ∀ θ : body, (z,shift z + ρ • read θ.val) ∈ G.guard) :
    let mark : X → body → MeanAngularMark n := registeredAngularMark R N G shift read ρ
    (∀ z ∈ R.domain, Integrable (fun θ => R.primaryIntegrand z (mark z θ)) law) ∧
    ContDiffOn ℝ ∞ (fun z => R.primaryColumn z law (mark z)) R.domain := by
  intro mark
  letI : CompactSpace body := isCompact_iff_compactSpace.mp compact
  let point := fun p : P × X => (p.2,shift p.2 + ρ • read p.1)
  let zone := (Prod.snd ⁻¹' R.domain : Set (P × X))
  let patch := zone ∩ point ⁻¹' G.guard
  have po : IsOpen zone := R.openDomain.preimage continuous_snd
  have smooth : ContDiffOn ℝ ∞ point zone := by
    have dep : ContDiffOn ℝ ∞ (fun p : P × X => shift p.2) zone :=
      reg.comp contDiffOn_snd (fun _ h => h)
    exact contDiffOn_snd.prodMk (dep.add (contDiffOn_const.smul
      ((read.contDiff.comp contDiff_fst).contDiffOn)))
  have op : IsOpen patch := smooth.continuousOn.isOpen_inter_preimage po G.isOpen_guard
  have jet : ContDiffOn ℝ ∞ (fun p => G.unitColumn (point p)) patch :=
    G.unitColumn_smooth.comp (smooth.mono (show patch ⊆ zone from inter_subset_left))
      (fun _ h => h.2)
  have through (z : X) (hz : z ∈ R.domain) (θ : body) : (θ.val,z) ∈ patch :=
    ⟨hz, inside z hz θ⟩
  have sameColumn (z : X) (hz : z ∈ R.domain) (θ : body) :
      R.primaryIntegrand z (mark z θ) = G.unitColumn (point (θ.val,z)) := by
    dsimp only [mark,registeredAngularMark,NativeAngularField.unitColumn,point]
    rw [R.complexColumnMark_value]
    simp only [NormalMeanChart.groundEnergy,ground z hz,same]
  constructor
  · intro z hz
    have route : Continuous (fun θ : body => (θ.val,z)) :=
      continuous_subtype_val.prodMk continuous_const
    have live : Continuous (fun θ : body => G.unitColumn (point (θ.val,z))) :=
      continuous_iff_continuousAt.mpr fun θ =>
        (jet.continuousOn.continuousAt (op.mem_nhds (through z hz θ))).comp route.continuousAt
    have real : Continuous (fun θ : body => R.primaryIntegrand z (mark z θ)) := by
      simp_rw [sameColumn z hz]
      exact live
    exact real.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  · apply (compact_parameter_integral_smoothOn law patch op R.domain R.openDomain
      (fun p => G.unitColumn (point p)) jet ((↑) : body → P) continuous_subtype_val through).congr
    intro z hz
    exact integral_congr_ae (ae_of_all _ (sameColumn z hz))

end Column

/-- Assemble the actual offset laws and two-polarization marks on a
single physical owner. The product Haar law and its positive densities
can be instantiated before the affine offset and radius are chosen. -/
theorem registered_angular_cover
    {basis : Module.Basis (Fin n) ℝ X}
    (same : N.stress = R.stress)
    (ground : ∀ z ∈ R.domain, N.groundVector z = R.groundVector z)
    {s d count : ℕ} {K γ : ℝ} (positive : 0 < s) (cap : s ≤ count) (margin : 0 < γ)
    (center : R.domain)
    (coordinates : ∀ z : R.domain, (R.row z.val).ker ≃L[ℝ] E d)
    (compact : IsCompact body) (μ : Measure P) [μ.IsAddHaarMeasure]
    (density : Fin s → ℝ≥0)
    {W : Fin s → Type} [∀ a,NormedAddCommGroup (W a)] [∀ a,NormedSpace ℝ (W a)]
    [∀ a,FiniteDimensional ℝ (W a)] [∀ a,MeasurableSpace (W a)] [∀ a,BorelSpace (W a)]
    {ξ : ∀ a, X × W a → StrongDual ℝ X} {anchor : ∀ a, X × W a}
    (field : ∀ a, NativeAngularField (Z:=W a) N basis (fderiv ℝ N.row) (ξ a) (anchor a))
    (shift : ∀ a, X → W a) (read : ∀ a, P →L[ℝ] W a) (ρ : ℝ)
    (reg : ∀ a, ContDiffOn ℝ ∞ (shift a) R.domain)
    (inside : ∀ a, ∀ z ∈ R.domain, ∀ θ : body,
      (z,shift a z + ρ • read a θ.val) ∈ (field a).guard) :
    let laws := fun a => (compactMaterialHaar body μ).withDensity (fun _ => (density a : ℝ≥0∞))
    let mark : X → Fin s → body → MeanAngularMark n :=
      fun z a => registeredAngularMark R N (field a) (shift a) (read a) ρ z
    let vector := fun (z : R.domain) a =>
      coordinates z (R.projectMean z.val z.property (R.primaryColumn z.val (laws a) (mark z.val a)))
    (∀ a, ‖vector center a‖ ≤ K) →
    (∀ u : E d, ‖u‖ = 1 → ∃ a, γ ≤ inner ℝ (vector center a) u) →
    (∀ z a, ‖vector z a - vector center a‖ ≤ γ/2) →
    0 < registeredMaterialFloor K γ count ∧
    (∀ a, ContDiffOn ℝ ∞ (fun z => R.primaryColumn z (laws a) (mark z a)) R.domain) ∧
    ∃ (A : (z : R.domain) → PhysicalMeanCover R z.val z.property body)
      (labels : ∀ z : R.domain, Fin s ≃ ((b : Fin (A z).count) × Fin ((A z).menu b).count)),
      (∀ z a, ((A z).menu (labels z a).1).law (labels z a).2 = laws a) ∧
      (∀ (z : R.domain) a (θ : body),
        let pt := (z.val,shift a z.val + ρ • read a θ.val)
        let β := (field a).right pt
        ((A z).menu (labels z a).1).mark (labels z a).2 θ =
          R.complexColumnMark z.val (ξ a pt) (β 0) (β 1)
            (nativeGaussianMass (markHessianForm ((field a).hessian pt)
              (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM))) ∧
      (∀ z b, (A z).mask b = 1 ∧ (A z).guard b = 1) ∧
      (∀ z b, (A z).mask b ≠ 0 → (A z).guard b = 1) ∧
      (∀ z b, ((A z).guard b)^2 ≤ 1) ∧
      (∀ z b j, ((A z).menu b).positiveWeight j ∈
        Icc (registeredMaterialFloor K γ count) (count:ℝ)) ∧
      ∀ (z : R.domain) (grade : ℕ) (C : ℝ) (H : StrongDual ℝ S) (v : (R.row z.val).ker),
        (A z).leading ((A z).selected grade C H) v = H v := by
  intro laws mark vector normed test close
  letI : CompactSpace body := isCompact_iff_compactSpace.mp compact
  letI : IsFiniteMeasure (compactMaterialHaar body μ) := (compactMaterialHaar_spec body μ compact).1
  have ready (a : Fin s) :
      (∀ z ∈ R.domain, Integrable (fun θ => R.primaryIntegrand z (mark z a θ)) (laws a)) ∧
        ContDiffOn ℝ ∞ (fun z => R.primaryColumn z (laws a) (mark z a)) R.domain := by
    letI : IsFiniteMeasure (laws a) :=
      compactMaterialHaar_weight_finite (compactMaterialHaar body μ) (fun _ => density a) continuous_const
    exact registered_angular_column R N same ground compact (laws a) (field a)
      (shift a) (read a) ρ (reg a) (inside a)
  obtain ⟨pos,A,labels,_,identity,marks,_,mask,shield,size,weights,solve⟩ :=
    registered_measured_sheet_cover R positive cap margin center coordinates laws
      (fun z => mark z.val) (fun z a => (ready a).1 z.val z.property) normed test close
  exact ⟨pos,fun a => (ready a).2,A,labels,identity,marks,mask,shield,size,weights,solve⟩

#print axioms registered_angular_column
#print axioms registered_angular_cover
end CriticalEmbedding.Endpoint
