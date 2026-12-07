import CriticalEmbedding.Stress.ReferenceNormalSprayPhysicalCompression
import CriticalEmbedding.Stress.ReferenceNormalSprayPulseCharts
import CriticalEmbedding.Stress.ReferenceNormalSprayElection
import CriticalEmbedding.Stress.ReferenceNormalSprayChartDimensions
import Mathlib.Geometry.Manifold.VectorBundle.Hom

noncomputable section

open Bundle Manifold Set Filter Real MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Topology ContDiff TensorProduct BigOperators InnerProductSpace

namespace CriticalEmbedding.Stress

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance electionRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance electionSquareNormed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

local notation "En" k:arg => EuclideanSpace ℝ (Fin k)
local notation "Pulse" => Set.Icc (0 : ℝ) 1
local notation "Torus" p:arg => (Fin p → Real.Angle)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold (𝓡 n) ∞ M]

local notation "F" => SymmetricSquare (En n)
local notation "V" => VectorBundleCore.Fiber (CriticalEmbedding.Phase1.stressBundleCore (𝓡 n) M)
local notation "Y" => (M × Pulse)
local notation "PulseModel" => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "Z" p:arg => (Y × Torus p)
local notation "Amb" => En (2*n-1)
local notation "Label" => Fin (4*n)
local notation "Held" => (Fin ((n-2)*(n-1)/2) → ℝ)
local notation "Raw" => (Label → En 4 →L[ℝ] Amb)
local notation "HomTo" W:arg => (fun x : M ↦ V x →L[ℝ] (Bundle.Trivial M W) x)

private local instance electionFiberNormed (x : M) : NormedAddCommGroup (V x) :=
  inferInstanceAs (NormedAddCommGroup F)

private local instance electionFiberSpace (x : M) : NormedSpace ℝ (V x) :=
  inferInstanceAs (NormedSpace ℝ F)


attribute [local instance] NewBatch05.realAngleChartedSpace
local notation "TMdl" p:arg => (Fin p → En 1)
local notation "Xmdl" p:arg => (En n × (ℝ × TMdl p))
local notation "MarkModel" p:arg => ModelWithCorners.prod PulseModel 𝓘(ℝ, TMdl p)
local notation "StressModel" => En (Module.finrank ℝ F)

private local instance electionTorusChart (p : ℕ) :
    ChartedSpace (TMdl p) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p ↦ En 1) (fun _ : Fin p ↦ Real.Angle)

private local instance electionStressSmooth :
    (CriticalEmbedding.Phase1.stressBundleCore (𝓡 n) M).IsContMDiff (𝓡 n) ∞ :=
  CriticalEmbedding.Phase1.stressBundleCore_isContMDiff (𝓡 n) M

/-- A smooth physical Hom-section evaluated in one fixed stress trivialization,
using the specified continuous linear coordinates for its model fiber. -/
private theorem pulse_row_coordinates {X T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup T] [NormedSpace ℝ T]
    (U : Set X) (μ : X → M) (hμ : ContMDiffOn 𝓘(ℝ, X) (𝓡 n) ∞ μ U)
    (A : (x : X) → V (μ x) →L[ℝ] T)
    (hA : ContMDiffOn 𝓘(ℝ, X) ((𝓡 n).prod 𝓘(ℝ, F →L[ℝ] T)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] T) (E := HomTo T) (μ x) (A x)) U)
    (b : M) (hb : ∀ x ∈ U, μ x ∈ (trivializationAt F V b).baseSet)
    (L : F ≃L[ℝ] StressModel) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x).comp
      (((trivializationAt F V b).symmL ℝ (μ x)).comp L.symm.toContinuousLinearMap)) U := by
  intro x hx
  apply contDiffWithinAt_clm_apply.mpr
  intro u
  let e := trivializationAt F V b
  have hv : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun m ↦ TotalSpace.mk' F (E := V) m (e.symmL ℝ m (L.symm u))) (μ x) := by
    apply (e.contMDiffAt_section_iff (hb x hx)).mpr
    apply (contMDiffAt_const (c := L.symm u)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds (hb x hx)] with m hm
    rw [e.symmL_apply hm, e.apply_mk_symm hm]
  have hh := ContMDiffWithinAt.clm_bundle_apply (F₁ := F) (E₁ := V)
    (F₂ := T) (E₂ := Bundle.Trivial M T) (b := μ) (ϕ := A)
    (v := fun m ↦ e.symmL ℝ (μ m) (L.symm u)) (hA x hx)
    (hv.comp_contMDiffWithinAt x (hμ x hx))
  apply contMDiffWithinAt_iff_contDiffWithinAt.mp
  have hsnd (m : M) (v : T) :
      ((Trivial.trivialization M T) (TotalSpace.mk' T (E := Trivial M T) m v)).2 = v := rfl
  have hval : L.symm.toContinuousLinearMap u = L.symm u := rfl
  simpa only [Trivial.fiberBundle_trivializationAt', hsnd, ContinuousLinearMap.comp_apply, hval, e]
    using (contMDiffWithinAt_totalSpace.mp hh).2

set_option maxHeartbeats 2400000 in
/-- On the physical pulse and torus mark space, the finite material atlas and
the countable kernel charts elect one raw parameter. A bad sheet only pays its
witness dimension and its coverage in these same joint reading coordinates. -/
theorem referenceNormalSprayGlobalFamily_physical_bad_projection_null_and_election
    [CompactSpace M] (hn : 2 ≤ n) (p : ℕ) (f : M → Amb)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, Amb) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, Amb) f x))
    (R χ : Label → Y → ℝ) (A : Label → Y → En 4 →L[ℝ] Amb)
    (hR : ∀ i y, 0 < R i y) (hRs : ∀ i, ContMDiff PulseModel 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff PulseModel 𝓘(ℝ) ∞ (χ i))
    (hA : ∀ i, ContMDiff PulseModel 𝓘(ℝ, En 4 →L[ℝ] Amb) ∞ (A i))
    (hnA : ∀ y i v, A i y v ∈ normalSpace (I := 𝓡 n) f y.1)
    (henergy : ∀ y i, (∑ j : Fin 4, ‖A i y (EuclideanSpace.single j 1)‖ ^ 2) = R i y ^ 2)
    (angle : Z p → Label → Real.Angle) (r r₁ : Label → Real.Angle → En 4)
    (hr : ∀ i, ContMDiff (MarkModel p) 𝓘(ℝ, En 4) ∞ (fun z ↦ r i (angle z i)))
    (hr₁ : ∀ i, ContMDiff (MarkModel p) 𝓘(ℝ, En 4) ∞ (fun z ↦ r₁ i (angle z i)))
    (hlin : ∀ z i, LinearIndependent ℝ ![r i (angle z i), r₁ i (angle z i)])
    (hplateau : ∀ z : Z p, ∀ i, χ i z.1 = 1)
    (hrank : ∀ z : Z p, ∀ i, 3 ≤ Module.finrank ℝ
      (((A i z.1).codRestrict (normalSpace (I := 𝓡 n) f z.1.1) (hnA z.1 i)).toLinearMap.range))
    (held : (z : Z p) → V z.1.1 →L[ℝ] Held) (row : (z : Z p) → Label → V z.1.1 →L[ℝ] ℝ)
    (hh : ContMDiff (MarkModel p) ((𝓡 n).prod 𝓘(ℝ, F →L[ℝ] Held)) ∞
      (fun z ↦ TotalSpace.mk' (F →L[ℝ] Held) (E := HomTo Held) z.1.1 (held z)))
    (hrow : ∀ i, ContMDiff (MarkModel p) ((𝓡 n).prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := HomTo ℝ) z.1.1 (row z i)))
    (hheld : ∀ z, Function.Surjective (held z))
    (hdetect : ∀ z, ∀ w : (held z).ker, (∀ i, row z i w = 0) → w = 0) :
    let S := fun z : Z p ↦ normalSpace (I := 𝓡 n) f z.1.1
    let Ω := referenceNormalSprayGlobalFamily (I := 𝓡 n) f (Prod.fst : Y → M) R χ A
    let d := fun z i ↦ ![r i (angle z i), r₁ i (angle z i)]
    let rowK := fun z i ↦ (row z i).comp (held z).ker.subtypeL
    let Cseed := fun z ↦ ∑ i : Label, (rowK z i).smulRight
      (((A i z.1).codRestrict (S z) (hnA z.1 i)) (d z i 0))
    (∀ z, Function.Surjective (Cseed z)) →
    ∃ hΩ : ∀ q y i v, Ω q y i v ∈ normalSpace (I := 𝓡 n) f y.1,
      let familyAt : Raw → (y : Y) → Label → En 4 →ₗ[ℝ] normalSpace (I := 𝓡 n) f y.1 :=
        fun q y i ↦ ((Ω q y i).codRestrict _ (hΩ q y i)).toLinearMap
      let G := fun (z : Z p) (q : Raw) i j ↦ familyAt q z.1 i (d z i j)
      let heldL : (z : Z p) → V z.1.1 →ₗ[ℝ] Held := fun z ↦ (held z).toLinearMap
      let rowL : (z : Z p) → Label → V z.1.1 →ₗ[ℝ] ℝ := fun z i ↦ (row z i).toLinearMap
      let slow : Z p → Y := Prod.fst
      let K : Raw → (z : Z p) → Submodule ℝ (held z).ker := fun q z ↦
        Phase1.signedKernel («V» := fun y : Y ↦ V y.1)
          (E := fun y : Y ↦ normalSpace (I := 𝓡 n) f y.1) slow heldL rowL (familyAt q) angle r z
      let BadPred := (z : Z p) → Submodule ℝ (held z).ker → (Label → S z) → Prop
      let Physical := fun (bad : BadPred) q z ↦ bad z (K q z) (fun i ↦ G z q i 1)
      ContMDiff (𝓘(ℝ, Raw).prod PulseModel) 𝓘(ℝ, Raw) ∞ (fun a : Raw × Y ↦ Ω a.1 a.2) ∧
      (∀ y i, Ω 0 y i = A i y) ∧ (∀ q y i, Phase1.energySq (familyAt q) y i = R i y ^ 2) ∧
      ∃ ε > 0,
        let P := Metric.ball (0 : Raw) ε
        (∀ q ∈ P, ∀ z : Z p, (∀ i, Phase1.rankAtLeastThree (familyAt q) z.1 i) ∧
          Function.Surjective (Phase1.compression («V» := fun y : Y ↦ V y.1)
            (E := fun y : Y ↦ normalSpace (I := 𝓡 n) f y.1) slow heldL rowL (familyAt q) angle r z) ∧
          HasFDerivAt (G z) (fderiv ℝ (G z) q) q ∧ Function.Surjective (fderiv ℝ (G z) q)) ∧
        let σ : ℝ → Pulse := fun t ↦ ⟨(1 + Real.sin t)/2, by
          constructor <;> linarith [Real.neg_one_le_sin t, Real.sin_le_one t]⟩
        let pulseD := fun a : M × Torus p ↦ (chartAt (En n) a.1).target ×ˢ
          (univ ×ˢ (chartAt (TMdl p) a.2).target : Set (ℝ × TMdl p))
        let mark := fun (b : (M × Torus p) × M) (x : Xmdl p) ↦
          (((chartAt (En n) b.1.1).symm x.1, σ x.2.1), (chartAt (TMdl p) b.1.2).symm x.2.2)
        let O := fun b : (M × Torus p) × M ↦
          pulseD b.1 ∩ (fun x ↦ (mark b x).1.1) ⁻¹' (trivializationAt F V b.2).baseSet
        let L := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv.trans
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ F) ↦ ℝ)).symm
        let s := fun (b : (M × Torus p) × M) x (hx : x ∈ O b) ↦
          ((trivializationAt F V b.2).continuousLinearEquivAt ℝ (mark b x).1.1 hx.2).trans L
        let undo := fun (b : (M × Torus p) × M) x ↦
          ((trivializationAt F V b.2).symmL ℝ (mark b x).1.1).comp L.symm.toContinuousLinearMap
        let heldE := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ((n-2)*(n-1)/2) ↦ ℝ)).symm
        let Bm : ((M × Torus p) × M) → Xmdl p → StressModel →L[ℝ] En ((n-2)*(n-1)/2) :=
          fun b x ↦ heldE.toContinuousLinearMap.comp ((held (mark b x)).comp (undo b x))
        let ρ : ((M × Torus p) × M) → Xmdl p → Label → StressModel →L[ℝ] ℝ :=
          fun b x i ↦ (row (mark b x) i).comp (undo b x)
        let geometricIn := fun (W₀ : Type) [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
            [FiniteDimensional ℝ W₀] (b : (M × Torus p) × M) (covered : BadPred → Prop)
            (s' : (x : Xmdl p) → x ∈ O b → V (mark b x).1.1 ≃L[ℝ] W₀)
            (Bm' : Xmdl p → W₀ →L[ℝ] En ((n-2)*(n-1)/2))
            (ρ' : Xmdl p → Label → W₀ →L[ℝ] ℝ) ↦
          let Host := P ×ˢ O b
          ∃ c : Set (↥Host), c.Countable ∧ ∃ patch : c → Set (Raw × (Xmdl p)),
            (⋃ i : c, patch i) = Host ∧
            ∃ (U : c → Set (Xmdl p)) (hU : ∀ i, U i ⊆ (O b))
              (J : (i : c) → (Xmdl p) → (Bm' i.1.1.2).ker →L[ℝ] W₀)
              (eW : (i : c) → ∀ x, x ∈ U i → (Bm' i.1.1.2).ker ≃L[ℝ] (held (mark b x)).ker)
              (eS : (i : c) → ∀ x, x ∈ U i → S (mark b x) ≃L[ℝ] S (mark b i.1.1.2)),
              (∀ i, IsOpen (U i) ∧ i.1.1.2 ∈ U i ∧ ContDiffOn ℝ ∞ (J i) (U i) ∧
                (∀ x (hx : x ∈ U i) w, s' x (hU i hx) (eW i x hx w : V (mark b x).1.1) = J i x w) ∧
                ∀ x (hx : x ∈ U i) (v : S (mark b x)),
                  (S (mark b i.1.1.2)).orthogonalProjectionOnto (v : Amb) = eS i x hx v) ∧
              let τ : (a : c) → (Xmdl p) → Label → (Bm' a.1.1.2).ker →L[ℝ] ℝ := fun a x i ↦ (ρ' x i).comp (J a x)
              let ν : (a : c) → Amb →L[ℝ] S (mark b a.1.1.2) :=
                fun a ↦ (S (mark b a.1.1.2)).orthogonalProjectionOnto
              let C : (a : c) → Raw × (Xmdl p) → (Bm' a.1.1.2).ker →L[ℝ] S (mark b a.1.1.2) := fun a p ↦ ∑ i, (τ a p.2 i).smulRight
                (ν a (Ω p.1 (slow (mark b p.2)) i (r i (angle (mark b p.2) i))))
              let B : (a : c) → (Bm' a.1.1.2).ker →L[ℝ] S (mark b a.1.1.2) := fun a ↦ C a a.1.1
              ∃ hB : ∀ a, Function.Surjective (B a),
                let Ψ : (a : c) → Raw × (Xmdl p) → ((B a).ker →L[ℝ] (B a).kerᗮ) × (Label → S (mark b a.1.1.2)) :=
                  fun a p ↦ (supportedRankKernelGraph (B a) (hB a) (C a p),
                    fun i ↦ ν a (Ω p.1 (slow (mark b p.2)) i (r₁ i (angle (mark b p.2) i))))
                ∃ hDU : ∀ a, patch a ⊆ P ×ˢ U a,
                  (∀ a, ContDiffOn ℝ ∞ (C a) (univ ×ˢ U a) ∧ IsOpen (patch a) ∧ a.1.1 ∈ patch a ∧
                    (∀ p ∈ patch a, (supportedKernelRightBlock
                      (supportedRankKernelChartOperator (B a) (hB a) (C a p))).IsInvertible) ∧
                    ContDiffOn ℝ ∞ (Ψ a) (patch a) ∧
                    (∀ p ∈ patch a, let Fp := fun b : Raw ↦ Ψ a (b, p.2)
                      HasFDerivAt Fp (fderiv ℝ Fp p.1) p.1 ∧ Function.Surjective (fderiv ℝ Fp p.1)) ∧
                    ∀ p (hp : p ∈ patch a), ((supportedKernelParametrization (B a) (hB a) (C a p)).range).map
                      (eW a p.2 (hDU a hp).2).toLinearMap =
                      K p.1 (mark b p.2)) ∧
                  (∀ a, Module.finrank ℝ ((B a).ker →L[ℝ] (B a).kerᗮ) = n * (n - 1)) ∧
                  ∀ bad : BadPred, covered bad ↔
                    ∃ (L : c → Set ℕ) (m : (a : c) → L a → ℕ),
                      let T := fun (a : c) (j : L a) ↦ Fin (m a j) → ℝ
                      ∃ (Oγ : (a : c) → (j : L a) → Set ((Label → S (mark b a.1.1.2)) × (Xmdl p × T a j)))
                        (γ : (a : c) → (j : L a) → (Label → S (mark b a.1.1.2)) × (Xmdl p × T a j) →
                          ((B a).ker →L[ℝ] (B a).kerᗮ)),
                        (∀ a j, IsOpen (Oγ a j)) ∧ (∀ a j, ContDiffOn ℝ ∞ (γ a j) (Oγ a j)) ∧
                        (∀ a j, n + 1 + p + m a j < n * (n - 1)) ∧
                        ∀ a p, p ∈ patch a → Physical bad p.1 (mark b p.2) → ∃ (j : L a) (t : T a j),
                          ((Ψ a p).2, p.2, t) ∈ Oγ a j ∧ (Ψ a p).1 = γ a j ((Ψ a p).2, p.2, t)
        let Geom := fun b covered ↦ geometricIn StressModel b covered (s b) (Bm b) (ρ b)
        let eRaw : Raw ≃L[ℝ] (Fin (Module.finrank ℝ Raw) → ℝ) :=
          (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv
        ∃ atlas : Finset ((M × Torus p) × M),
          (∀ z, ∃ b ∈ atlas, ∃ x ∈ O b, mark b x = z) ∧
          ∃ covered : (↥atlas) → BadPred → Prop, (∀ b, Geom b.1 (covered b)) ∧
            ∀ bad, (∀ b, covered b bad) →
              volume ((fun w : Raw × Z p ↦ eRaw w.1) '' {w | w.1 ∈ P ∧ Physical bad w.1 w.2}) = 0 ∧
                ∀ P' : Set Raw, P' ⊆ P → IsOpen P' → P'.Nonempty →
                  ∃ q ∈ P', ∀ z, ¬ Physical bad q z := by
  classical
  intro S Ω d rowK Cseed hseed
  have hrd (i : Label) (j : Fin 2) : Continuous (fun z ↦ d z i j) := by
    fin_cases j
    · exact (hr i).continuous
    · exact (hr₁ i).continuous
  have hball := referenceNormalSprayGlobalFamily_exists_physical_compression_ball p f hf hinj R χ A
    hR hRs hχ hA hnA henergy d hrd hlin hplateau hrank held row hh.continuous
    (fun i ↦ (hrow i).continuous) hheld hseed
  refine hball.elim (fun hΩ hball' ↦ ⟨hΩ, ?_⟩)
  intro familyAt G heldL rowL slow K BadPred Physical
  refine ⟨hball'.1, hball'.2.1, hball'.2.2.1, ?_⟩
  refine hball'.2.2.2.elim (fun ε he ↦ ⟨ε, he.1, ?_⟩)
  intro P
  have hall (q : Raw) (hq : q ∈ P) (z : Z p) :
      (∀ i, Phase1.rankAtLeastThree (familyAt q) z.1 i) ∧
      Function.Surjective (Phase1.compression («V» := fun y : Y ↦ V y.1)
        (E := fun y : Y ↦ normalSpace (I := 𝓡 n) f y.1) slow heldL rowL (familyAt q) angle r z) ∧
      HasFDerivAt (G z) (fderiv ℝ (G z) q) q ∧ Function.Surjective (fderiv ℝ (G z) q) := by
    have h := he.2 q hq z
    refine ⟨h.1, ?_, h.2.2⟩
    intro v
    obtain ⟨w, hw⟩ := h.2.1 v
    refine ⟨w, ?_⟩
    rw [Phase1.compression_apply]
    change (∑ i : Label, (rowK z i).smulRight (G z q i 0)) w = v at hw
    change (∑ i : Label, row z i (w : V z.1.1) • G z q i 0) = v
    simpa only [rowK, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using hw
  refine ⟨hall, ?_⟩
  intro σ pulseD mark O L s undo heldE Bm ρ geometricIn Geom eRaw
  have hpulse := referenceNormalSpray_exists_finite_open_pulse_mark_charts n p M
  have hdimX : Module.finrank ℝ (Xmdl p) = n + 1 + p := hpulse.1
  refine hpulse.2.elim (fun pulseCenters hpc ↦ ?_)
  let Vset := fun m : M ↦ (trivializationAt F V m).baseSet
  have hcover : (univ : Set M) ⊆ ⋃ m, Vset m := fun x _ ↦
    mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt F V x⟩
  obtain ⟨stressCenters, hsc⟩ := isCompact_univ.elim_finite_subcover Vset
    (fun m ↦ (trivializationAt F V m).open_baseSet) hcover
  let atlas := pulseCenters ×ˢ stressCenters
  have hcov : ∀ z : Z p, ∃ b ∈ atlas, ∃ x ∈ O b, mark b x = z := by
    intro z
    obtain ⟨a, ha, x, hx, hz⟩ := hpc.2 z
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hsc (mem_univ z.1.1))
    obtain ⟨hm', hzm⟩ := mem_iUnion.mp hm
    have heq : mark (a,m) x = z := hz
    refine ⟨(a,m), Finset.mem_product.mpr ⟨ha, hm'⟩, x, ⟨hx, ?_⟩, heq⟩
    exact (congrArg (fun z : Z p ↦ z.1.1 ∈ Vset m) heq).mpr hzm
  refine ⟨atlas, hcov, ?_⟩
  have hpc' (b : ↥atlas) : b.1.1 ∈ pulseCenters := (Finset.mem_product.mp b.property).1
  have hmk₀ (b : ↥atlas) : ContMDiffOn 𝓘(ℝ, Xmdl p) (MarkModel p) ∞
      (mark b.1) (pulseD b.1.1) := (hpc.1 _ (hpc' b)).2
  have hO (b : ↥atlas) : IsOpen (O b.1) :=
    (hmk₀ b).continuousOn.fst.fst.isOpen_inter_preimage (hpc.1 _ (hpc' b)).1
      (trivializationAt F V b.1.2).open_baseSet
  have hmk (b : ↥atlas) : ContMDiffOn 𝓘(ℝ, Xmdl p) (MarkModel p) ∞
      (mark b.1) (O b.1) := (hmk₀ b).mono inter_subset_left
  have hslow (b : ↥atlas) : ContMDiffOn 𝓘(ℝ, Xmdl p) PulseModel ∞
      (fun x ↦ (mark b.1 x).1) (O b.1) := contMDiff_fst.comp_contMDiffOn (hmk b)
  have hmaterial (b : ↥atlas) : ContMDiffOn 𝓘(ℝ, Xmdl p) (𝓡 n) ∞
      (fun x ↦ (mark b.1 x).1.1) (O b.1) := contMDiff_fst.comp_contMDiffOn (hslow b)
  have hBm (b : ↥atlas) : ContDiffOn ℝ ∞ (Bm b.1) (O b.1) := by
    refine contDiffOn_const.clm_comp ?_
    exact pulse_row_coordinates (O b.1) _ (hmaterial b) (fun x ↦ held (mark b.1 x))
      (hh.comp_contMDiffOn (hmk b)) b.1.2 (fun _ hx ↦ hx.2) L
  have hρ (b : ↥atlas) (i : Label) : ContDiffOn ℝ ∞ (fun x ↦ ρ b.1 x i) (O b.1) :=
    pulse_row_coordinates (O b.1) _ (hmaterial b) (fun x ↦ row (mark b.1 x) i)
      ((hrow i).comp_contMDiffOn (hmk b)) b.1.2 (fun _ hx ↦ hx.2) L
  have hback (b : ↥atlas) (x : Xmdl p) (hx : x ∈ O b.1) (v : V (mark b.1 x).1.1) :
      undo b.1 x (s b.1 x hx v) = v := by
    let tr := trivializationAt F V b.1.2
    change tr.symmL ℝ _ (L.symm (L ((tr.continuousLinearEquivAt ℝ _ hx.2) v))) = v
    rw [L.symm_apply_apply]
    rw [tr.coe_continuousLinearEquivAt_eq (R := ℝ) hx.2]
    exact tr.symmL_continuousLinearMapAt (R := ℝ) hx.2 v
  have htable := referenceNormalSprayGlobalFamily_allMarks_bad_projection_null_and_election
    (I := 𝓡 n) (IY := PulseModel) («V» := fun y : Y ↦ V y.1)
    (κ := ↥atlas) (Xa := fun _ ↦ Xmdl p) (Wa := fun _ ↦ StressModel)
    f (Prod.fst : Y → M) R χ A hf hinj hball'.1 hΩ slow
    (fun b ↦ mark b.1) (fun b ↦ O b.1) hO
    (fun z ↦ by obtain ⟨b, hb, x, hx, hz⟩ := hcov z; exact ⟨⟨b,hb⟩, x, hx, hz⟩)
    hslow hmaterial heldL rowL
    (fun b ↦ s b.1) (fun b ↦ Bm b.1) (fun b ↦ ρ b.1) hBm hρ
    (fun b x hx v ↦ congrArg (fun w ↦ heldE (held (mark b.1 x) w)) (hback b x hx v))
    (fun b x hx i v ↦ congrArg (row (mark b.1 x) i) (hback b x hx v))
    angle r r₁ (fun b i ↦ ((hr i).comp_contMDiffOn (hmk b)).contDiffOn)
    (fun b i ↦ ((hr₁ i).comp_contMDiffOn (hmk b)).contDiffOn)
    (fun b x _ ↦ hdetect (mark b.1 x)) P Metric.isOpen_ball
    (fun _ _ z ↦ hheld z) (fun q hq z ↦ (hall q hq z).2.1)
    (fun q hq z ↦ (hall q hq z).2.2)
  refine htable.elim (fun covered hc ↦ ⟨covered, ?_, hc.2⟩)
  intro b
  refine (hc.1 b).elim (fun c h' ↦ ?_)
  refine h'.2.elim (fun patch hp ↦ ?_)
  refine hp.2.elim (fun U hu ↦ ?_)
  refine hu.elim (fun hU hj ↦ ?_)
  refine hj.elim (fun J hw ↦ ?_)
  refine hw.elim (fun eW hs ↦ ?_)
  refine hs.elim (fun eS hg ↦ ?_)
  refine hg.2.elim (fun hB hd ↦ ?_)
  refine hd.elim (fun hDU hresult ↦ ?_)
  refine ⟨c, h'.1, patch, hp.1, U, hU, J, eW, eS, hg.1, hB, hDU, hresult.1, ?_⟩
  let τ := fun (a : c) (x : Xmdl p) (i : Label) ↦ (ρ b.1 x i).comp (J a x)
  let ν := fun a : c ↦ (S (mark b.1 a.1.1.2)).orthogonalProjectionOnto
  let C := fun (a : c) (w : Raw × Xmdl p) ↦ ∑ i : Label, (τ a w.2 i).smulRight
    (ν a (Ω w.1 (slow (mark b.1 w.2)) i (r i (angle (mark b.1 w.2) i))))
  let B := fun a : c ↦ C a a.1.1
  have hdims (a : c) : Module.finrank ℝ ((B a).ker →L[ℝ] (B a).kerᗮ) = n*(n-1) := by
    let x := a.1.1.2
    let z := mark b.1 x
    exact (referenceNormalSpray_physical_signedKernel_chart_finranks n hn f z.1.1 (hinj z.1.1)
      (heldL z) (hheld z) (eW a x (hg.1 a).2.1).toLinearEquiv (B a) (hB a)).2.2.2.1
  refine ⟨hdims, ?_⟩
  intro bad
  refine (hresult.2 bad).trans ?_
  constructor <;> intro h
  all_goals
    refine h.elim (fun labels hm ↦ ?_)
    refine hm.elim (fun m hOγ ↦ ?_)
    refine hOγ.elim (fun Oγ hγ ↦ ?_)
    refine hγ.elim (fun γ hsheets ↦ ?_)
    refine ⟨labels, m, Oγ, γ, hsheets.1, hsheets.2.1, ?_, hsheets.2.2.2⟩
    intro a j
  · have hbound : Module.finrank ℝ (Xmdl p) + m a j <
        Module.finrank ℝ ((B a).ker →L[ℝ] (B a).kerᗮ) := hsheets.2.2.1 a j
    rwa [hdimX, hdims a] at hbound
  · change Module.finrank ℝ (Xmdl p) + m a j < Module.finrank ℝ ((B a).ker →L[ℝ] (B a).kerᗮ)
    rw [hdimX, hdims a]
    exact hsheets.2.2.1 a j

end CriticalEmbedding.Stress

