import CriticalEmbedding.Installation.FourPartMean
import CriticalEmbedding.Installation.FourPartInitialGraph
import CriticalEmbedding.Reference.H2Approximation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The same H2 initial graph for the realized terminal means

Regularity is checked on the retained scalar data and the actual coefficient
sections in a common ambient inner product space. The weak spaces themselves
may vary over the manifold. The geometry reserved from the original metric
precedes the data, the approximation and every native scale.
-/

noncomputable section
open Bundle Manifold Topology Set GlobalEmbedding.Paper
open scoped BigOperators InnerProductSpace ContDiff
namespace CriticalEmbedding.Installation
open SlowDebit

namespace TerminalFourierData

variable {n : ℕ} {Ord Res Ax Mode Site P M : Type*} {V : M → Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [Fintype P]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  (T : TerminalFourierData P Res Mode M V) (D : FourPartData Ord Res Ax Mode Site M)

/-- Smoothness of the physical input functions that survive installation.
Coefficients are measured after inclusion into the ambient space; discarded
terminal phase and energy placeholders in D carry no regularity conditions. -/
structure SmoothInputs {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (J : (x : M) → V x →ₗᵢ[ℝ] W) : Prop where
  ordinaryWeight : ∀ i ∈ D.ordinary, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (D.ordinaryWeight i)
  ordinaryPhase : ∀ i ∈ D.ordinary, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (D.ordinaryPhase i)
  pulseAmplitude : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ D.pulseAmplitude
  pulseEnergy : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ D.pulseEnergy
  pulsePhase : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ D.pulsePhase
  mask : ∀ j ∈ D.residual, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (D.residualMask j)
  cutoff : ∀ i ∈ D.axes, ∀ t ∈ D.sites i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (D.cutoff t)
  slow : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,P → ℝ) ∞ T.slow
  cosAccel : ∀ j ∈ D.residual, ∀ a, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,W) ∞ (fun x => J x (T.cosAccel j x a))
  sinAccel : ∀ j ∈ D.residual, ∀ a, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,W) ∞ (fun x => J x (T.sinAccel j x a))

theorem install_smooth_of_inputs {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (J : (x : M) → V x →ₗᵢ[ℝ] W) (h : T.SmoothInputs D (n := n) J) :
    (T.install D).Smooth (n := n) := by
  have hci (i : P) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (fun x => T.slow x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : P => ℝ) i).contDiff.comp_contMDiff h.slow
  have hread (k : P → ℤ) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (T.read k) :=
    ContMDiff.sum fun i _ => contMDiff_const.mul (hci i)
  have normSq (f : (x : M) → V x)
      (hf : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,W) ∞ (fun x => J x (f x))) :
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (fun x => ‖f x‖^2) := by
    simpa only [Function.comp_def, LinearIsometry.norm_map] using (contDiff_norm_sq ℝ).comp_contMDiff hf
  refine ⟨h.ordinaryWeight, h.ordinaryPhase, h.pulseAmplitude, h.pulseEnergy, h.pulsePhase,
    h.mask, ?_, fun j _ => hread (T.residualRow j), h.cutoff, fun l _ => hread (T.primaryU l),
    fun l _ => hread (T.primaryV l)⟩
  intro j hj
  apply contMDiff_const.mul
  apply ContMDiff.sum
  intro a _
  have hc := normSq (fun x => T.cosAccel j x a) (h.cosAccel j hj a)
  have hs := normSq (fun x => T.sinAccel j x a) (h.sinAccel j hj a)
  simpa only [div_eq_mul_inv, Pi.mul_def, Pi.add_def] using (hc.add hs).mul
    (contMDiff_const (c := ((harmonicOrder a : ℝ)^2)⁻¹))

/-- Separation concerns the elected formal rows, with the master test
restricted to each axis's active code support. -/
structure RowSeparation : Prop where
  master : ∀ i ∈ D.axes, Set.InjOn T.masterRow (activeMasterLabels D i)
  masterOpp : ∀ i ∈ D.axes, ∀ l ∈ activeMasterLabels D i,
    ∀ q ∈ activeMasterLabels D i, T.masterRow l + T.masterRow q ≠ 0
  residual : Set.InjOn T.harmonicRow (D.residual ×ˢ (Finset.univ : Finset (Fin 2)) : Finset _)
  residualOpp : ∀ l ∈ D.residual ×ˢ (Finset.univ : Finset (Fin 2)),
    ∀ q ∈ D.residual ×ˢ (Finset.univ : Finset (Fin 2)), T.harmonicRow l + T.harmonicRow q ≠ 0

/-- Retained ordinary and pulse debit plus the formal zero characters of
the two complete, actually assembled terminal Gram polynomials. -/
def meanValue (A : ℝ) (x : M) (v w : TangentSpace 𝓘(ℝ,E n) x) : ℝ :=
  A^2 * ((∑ i ∈ D.ordinary, (D.ordinaryRatio i)^2 * (D.ordinaryWeight i x)^2 *
    (mvfderiv 𝓘(ℝ,E n) (D.ordinaryPhase i) x v * mvfderiv 𝓘(ℝ,E n) (D.ordinaryPhase i) x w)) +
    D.pulseRatio^2 * (D.pulseAmplitude x)^2 * D.pulseEnergy x *
      (mvfderiv 𝓘(ℝ,E n) D.pulsePhase x v * mvfderiv 𝓘(ℝ,E n) D.pulsePhase x w)) +
    formalTrigMean (T.residualGram D A x v w) +
    ∑ i ∈ D.axes, formalTrigMean (T.masterGram D A i x v w)

theorem family_apply_eq_meanValue (h : T.RowSeparation D) (A : ℝ)
    (x : M) (v w : TangentSpace 𝓘(ℝ,E n) x) :
    (T.install D).family A x v w = T.meanValue D A x v w :=
  T.family_eq_terminal_means D A x v w h.master h.masterOpp h.residual h.residualOpp

/-- Equality of the weighted acceleration energies at every physical
point, with the denominator equal to the square of the harmonic order. -/
def PreservesEnergy (C B : (j : Res) → (x : M) → Fin 2 → V x) : Prop :=
  ∀ j x, (∑ i : Fin 2, (‖C j x i‖^2 + ‖B j x i‖^2)/(harmonicOrder i : ℝ)^2) =
    ∑ i : Fin 2, (‖T.cosAccel j x i‖^2 + ‖T.sinAccel j x i‖^2)/(harmonicOrder i : ℝ)^2

/-- Varying the optional coefficients within a fixed energy level gives
the same two-slot mean, including on a graph selected beforehand. -/
theorem meanValue_eq_of_preserved_energy (h : T.RowSeparation D)
    (C B : (j : Res) → (x : M) → Fin 2 → V x)
    (he : T.PreservesEnergy C B)
    (A : ℝ) (x : M) (v w : TangentSpace 𝓘(ℝ,E n) x) :
    ({T with cosAccel := C, sinAccel := B} : TerminalFourierData P Res Mode M V).meanValue D A x v w =
      T.meanValue D A x v w := by
  let T' : TerminalFourierData P Res Mode M V := {T with cosAccel := C, sinAccel := B}
  have h' : T'.RowSeparation D := ⟨h.master, h.masterOpp, h.residual, h.residualOpp⟩
  change T'.meanValue D A x v w = T.meanValue D A x v w
  rw [← T'.family_apply_eq_meanValue D h', ← T.family_apply_eq_meanValue D h]
  exact congrArg (fun d : FourPartData Ord Res Ax Mode Site M => d.family A x v w)
    (T.install_eq_of_preserved_energy D C B he)

end TerminalFourierData
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- One height, one reserved metric and one finite menu precede all
terminal profile choices. The same horizontal witness controls the actual
formal means for every optional change preserving their weighted energy.
The C¹ realization for the reserved metric supplies its approximation bounds. -/
theorem exists_initialGraph_for_terminal_means_of_c1 (hn : 7 ≤ n)
    (g : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ, E n) x y).toReal
    ∃ b : M → E (2*n+1),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) ∞ b ∧ IsEmbedding b ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) b x)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ g' : Reference.Draft.Metric n M, ∃ cb db : ℝ,
      0 < cb ∧ 0 < db ∧
      (∀ x v w, g'.inner x v w = g.inner x v w -
        δ^2 * inducedMetric (I := 𝓘(ℝ, E n)) b x v w) ∧
      (∀ x v, (1/2 : ℝ) * g.inner x v v ≤ g'.inner x v v ∧
        g'.inner x v v ≤ g.inner x v v) ∧
    ∃ (t : Finset M) (P : t → Set M) (K : t → Set (E n)),
      (∀ i : t, let e := chartAt (E n) (i : M)
        IsCompact (P i) ∧ P i ⊆ e.source ∧ K i = e '' P i ∧
          IsCompact (K i) ∧ K i ⊆ e.target) ∧
    ∃ chartFor : M → t, ∃ r > (0 : ℝ),
      (∀ x : M, let i := chartFor x
        x ∈ interior (P i) ∧ ∀ (s : {d : ℝ // 0 < d}), (s : ℝ) ≤ r →
          ∀ y : E n, ‖y‖ ≤ 1 →
            chartAt (E n) (i : M) x + (s : ℝ) • y ∈ interior (K i)) ∧
    ∃ B > (0 : ℝ), ∃ a > (0 : ℝ),
      ∀ (Ord Res Ax Mode Site CharIndex : Type*) (V : M → Type*) (W : Type*)
        [Fintype CharIndex] [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
        [NormedAddCommGroup W] [InnerProductSpace ℝ W]
        (T : TerminalFourierData CharIndex Res Mode M V) (D : FourPartData Ord Res Ax Mode Site M)
        (ι : (x : M) → V x →ₗᵢ[ℝ] W), T.SmoothInputs D (n := n) ι → T.RowSeparation D →
      ∃ L > (0 : ℝ),
        (∀ A : ℝ, Phase1.IsSmoothSymmetricTensor ((T.install D).family (n := n) A) ∧
          ∀ x v, |T.meanValue D A x v v| ≤ L * A^2 * g'.inner x v v) ∧
      ∀ f : M → E (2*n-1), Reference.Draft.c1Realizes g' f →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
        ∀ A : ℝ, 0 < A → A < A₀ →
        ∀ μ ε : ℝ, 0 < μ → 0 < ε →
        ∃ η > (0 : ℝ), η ≤ 1/4 ∧ ∃ u : M → E (2*n-1),
          ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ u ∧
          (∀ x, ‖u x - f x‖ ≤ C * A) ∧
          let F := initialCriticalGraph hn δ u b
          ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F ∧ IsEmbedding F ∧
          (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) F x)) ∧
          Reference.Draft.heightMargins F d cb db ∧
          (∀ x v w, originalResidual g F x v w =
            g'.inner x v w - inducedMetric (I := 𝓘(ℝ, E n)) u x v w) ∧
          (∀ x v, v ≠ 0 →
            let err := originalResidual g F x v v - T.meanValue D A x v v
            0 < err ∧ err < η * g'.inner x v v ∧ err < η * g.inner x v v) ∧
          (∀ C' B' : (j : Res) → (x : M) → Fin 2 → V x, T.PreservesEnergy C' B' →
            ∀ x v, v ≠ 0 →
              let T' : TerminalFourierData CharIndex Res Mode M V := { T with cosAccel := C', sinAccel := B' }
              let err := originalResidual g F x v v - T'.meanValue D A x v v
              0 < err ∧ err < η * g'.inner x v v ∧ err < η * g.inner x v v) ∧
          (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ) * g.inner x v v) ∧
          ∀ J : ℕ, ∃ s₀ > (0 : ℝ), s₀ ≤ r ∧ ∀ x : M,
            let e := chartAt (E n) ((chartFor x : t) : M)
            ∀ R : ℝ, ∀ hR : 0 < R, R ≤ s₀ → ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ 1 →
              let s : {v : ℝ // 0 < v} := ⟨R*τ, mul_pos hR hτ⟩
              ∀ y : E n, ‖y‖ ≤ 1 →
              fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) (e x) s) y ∈
                FirstJetClass.firstJets B a ∧
              (∀ j ≤ J, ‖iteratedFDeriv ℝ j (nativeSecondFormArray
                (nativePosition (F ∘ (e.symm : E n → M)) (e x) s)) y‖ / (A*τ) ≤ ε) ∧
              (∀ j ≤ J, ‖iteratedFDeriv ℝ (j+2)
                (nativePosition (F ∘ (e.symm : E n → M)) (e x) s) y‖ / (A*τ) ≤ ε) ∧
              (∀ k, 2 ≤ k → k ≤ J →
                ‖iteratedFDeriv ℝ k (nativePosition (F ∘ (e.symm : E n → M)) (e x) s) y‖ / μ ≤ ε) ∧
              (∀ j ≤ J, ‖iteratedFDeriv ℝ j (fun z => (μ^2)⁻¹ •
                initialSlowDefectCoordinates g ((T.install D).family A) F e (e x + (s : ℝ) • z)) y‖ ≤ ε) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨b, hb, hi, hd, δ, hδ, g', cb, db, hcb, hdb, hbase, hcomp,
      t, P, K, hblocks, chartFor, r, hr, hball, B, hB, a, ha, chooseData⟩ :=
    exists_initialGraph_for_fourPartDebit hn g
  refine ⟨b, hb, hi, hd, δ, hδ, g', cb, db, hcb, hdb, hbase, hcomp,
    t, P, K, hblocks, chartFor, r, hr, hball, B, hB, a, ha, ?_⟩
  intro Ord Res Ax Mode Site CharIndex V W _ _ _ _ _ T D ι hs hsep
  obtain ⟨L, hL, hfamily, chooseMap⟩ := chooseData Ord Res Ax Mode Site
    (T.install D) (T.install_smooth_of_inputs D ι hs)
  refine ⟨L, hL, ?_, ?_⟩
  · intro A
    refine ⟨(hfamily A).1, ?_⟩
    intro x v
    rw [← T.family_apply_eq_meanValue D hsep]
    exact (hfamily A).2 x v
  intro f hf
  have hcontract := Reference.approximationContract_of_c1Realizes (by omega : 3 ≤ n) g' hf
  obtain ⟨A₀, C, hA₀, hC, pick⟩ := chooseMap f hf hcontract
  refine ⟨A₀, C, hA₀, hC, ?_⟩
  intro A hA hsmall μ ε hμ hε
  obtain ⟨η, hη, hηsmall, u, hu, hclose, hF, hemb, hinj, hheight, hres, herr, hhalf, hnative⟩ :=
    pick A hA hsmall μ ε hμ hε
  refine ⟨η, hη, hηsmall, u, hu, hclose, hF, hemb, hinj, hheight, hres, ?_, ?_, hhalf, hnative⟩
  · intro x v hv
    simpa only [T.family_apply_eq_meanValue D hsep] using herr x v hv
  · intro C' B' henergy x v hv
    simpa only [T.meanValue_eq_of_preserved_energy D hsep C' B' henergy,
      T.family_apply_eq_meanValue D hsep] using herr x v hv

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Compatibility with callers passing a separate approximation contract. -/
theorem exists_initialGraph_for_terminal_means (hn : 7 ≤ n)
    (g : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ, E n) x y).toReal
    ∃ b : M → E (2*n+1),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) ∞ b ∧ IsEmbedding b ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) b x)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ g' : Reference.Draft.Metric n M, ∃ cb db : ℝ,
      0 < cb ∧ 0 < db ∧
      (∀ x v w, g'.inner x v w = g.inner x v w -
        δ^2 * inducedMetric (I := 𝓘(ℝ, E n)) b x v w) ∧
      (∀ x v, (1/2 : ℝ) * g.inner x v v ≤ g'.inner x v v ∧
        g'.inner x v v ≤ g.inner x v v) ∧
    ∃ (t : Finset M) (P : t → Set M) (K : t → Set (E n)),
      (∀ i : t, let e := chartAt (E n) (i : M)
        IsCompact (P i) ∧ P i ⊆ e.source ∧ K i = e '' P i ∧
          IsCompact (K i) ∧ K i ⊆ e.target) ∧
    ∃ chartFor : M → t, ∃ r > (0 : ℝ),
      (∀ x : M, let i := chartFor x
        x ∈ interior (P i) ∧ ∀ (s : {d : ℝ // 0 < d}), (s : ℝ) ≤ r →
          ∀ y : E n, ‖y‖ ≤ 1 →
            chartAt (E n) (i : M) x + (s : ℝ) • y ∈ interior (K i)) ∧
    ∃ B > (0 : ℝ), ∃ a > (0 : ℝ),
      ∀ (Ord Res Ax Mode Site CharIndex : Type*) (V : M → Type*) (W : Type*)
        [Fintype CharIndex] [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
        [NormedAddCommGroup W] [InnerProductSpace ℝ W]
        (T : TerminalFourierData CharIndex Res Mode M V) (D : FourPartData Ord Res Ax Mode Site M)
        (ι : (x : M) → V x →ₗᵢ[ℝ] W), T.SmoothInputs D (n := n) ι → T.RowSeparation D →
      ∃ L > (0 : ℝ),
        (∀ A : ℝ, Phase1.IsSmoothSymmetricTensor ((T.install D).family (n := n) A) ∧
          ∀ x v, |T.meanValue D A x v v| ≤ L * A^2 * g'.inner x v v) ∧
      ∀ f : M → E (2*n-1), Reference.Draft.c1Realizes g' f →
        Reference.Draft.approximationContract g' f →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
        ∀ A : ℝ, 0 < A → A < A₀ →
        ∀ μ ε : ℝ, 0 < μ → 0 < ε →
        ∃ η > (0 : ℝ), η ≤ 1/4 ∧ ∃ u : M → E (2*n-1),
          ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ u ∧
          (∀ x, ‖u x - f x‖ ≤ C * A) ∧
          let F := initialCriticalGraph hn δ u b
          ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F ∧ IsEmbedding F ∧
          (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) F x)) ∧
          Reference.Draft.heightMargins F d cb db ∧
          (∀ x v w, originalResidual g F x v w =
            g'.inner x v w - inducedMetric (I := 𝓘(ℝ, E n)) u x v w) ∧
          (∀ x v, v ≠ 0 →
            let err := originalResidual g F x v v - T.meanValue D A x v v
            0 < err ∧ err < η * g'.inner x v v ∧ err < η * g.inner x v v) ∧
          (∀ C' B' : (j : Res) → (x : M) → Fin 2 → V x, T.PreservesEnergy C' B' →
            ∀ x v, v ≠ 0 →
              let T' : TerminalFourierData CharIndex Res Mode M V := { T with cosAccel := C', sinAccel := B' }
              let err := originalResidual g F x v v - T'.meanValue D A x v v
              0 < err ∧ err < η * g'.inner x v v ∧ err < η * g.inner x v v) ∧
          (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ) * g.inner x v v) ∧
          ∀ J : ℕ, ∃ s₀ > (0 : ℝ), s₀ ≤ r ∧ ∀ x : M,
            let e := chartAt (E n) ((chartFor x : t) : M)
            ∀ R : ℝ, ∀ hR : 0 < R, R ≤ s₀ → ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ 1 →
              let s : {v : ℝ // 0 < v} := ⟨R*τ, mul_pos hR hτ⟩
              ∀ y : E n, ‖y‖ ≤ 1 →
              fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) (e x) s) y ∈
                FirstJetClass.firstJets B a ∧
              (∀ j ≤ J, ‖iteratedFDeriv ℝ j (nativeSecondFormArray
                (nativePosition (F ∘ (e.symm : E n → M)) (e x) s)) y‖ / (A*τ) ≤ ε) ∧
              (∀ j ≤ J, ‖iteratedFDeriv ℝ (j+2)
                (nativePosition (F ∘ (e.symm : E n → M)) (e x) s) y‖ / (A*τ) ≤ ε) ∧
              (∀ k, 2 ≤ k → k ≤ J →
                ‖iteratedFDeriv ℝ k (nativePosition (F ∘ (e.symm : E n → M)) (e x) s) y‖ / μ ≤ ε) ∧
              (∀ j ≤ J, ‖iteratedFDeriv ℝ j (fun z => (μ^2)⁻¹ •
                initialSlowDefectCoordinates g ((T.install D).family A) F e (e x + (s : ℝ) • z)) y‖ ≤ ε) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨b,hb,hi,hd,δ,hδ,g',cb,db,hcb,hdb,hbase,hcomp,
      t,P,K,hblocks,chartFor,r,hr,hball,B,hB,a,ha,choose⟩ :=
    exists_initialGraph_for_terminal_means_of_c1 hn g
  refine ⟨b,hb,hi,hd,δ,hδ,g',cb,db,hcb,hdb,hbase,hcomp,
    t,P,K,hblocks,chartFor,r,hr,hball,B,hB,a,ha,?_⟩
  intro Ord Res Ax Mode Site CharIndex V W _ _ _ _ _ T D ι hs hsep
  obtain ⟨L,hL,hbound,pick⟩ := choose Ord Res Ax Mode Site CharIndex V W T D ι hs hsep
  exact ⟨L,hL,hbound,fun f hf _ ↦ pick f hf⟩

#print axioms TerminalFourierData.install_smooth_of_inputs
#print axioms TerminalFourierData.family_apply_eq_meanValue
#print axioms TerminalFourierData.meanValue_eq_of_preserved_energy
#print axioms exists_initialGraph_for_terminal_means_of_c1
#print axioms exists_initialGraph_for_terminal_means

end CriticalEmbedding.Installation
