import CriticalEmbedding.NewBatch05.ChecksMaterialOperatorNorm
import CriticalEmbedding.NewBatch05.ChecksTorusSmoothness
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import GlobalEmbedding.Paper.LinearMapLowerBoundPerturbation

/-! Finite polynomial approximation of a smooth operator family in its material Hom bundle. -/

noncomputable section

open Bundle Manifold
open CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation.TerminalHaar
open GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology

namespace CriticalEmbedding.NewBatch05

private abbrev AngleModel := EuclideanSpace ℝ (Fin 1)

private local instance materialAngleChart : ChartedSpace AngleModel Real.Angle :=
  realAngleChartedSpace

private local instance materialTorusChart (P : Type*) [Fintype P] :
    ChartedSpace (P → AngleModel) (AngularTorus P) :=
  freeFiniteProductChartedSpace (fun _ : P => AngleModel) (fun _ : P => Real.Angle)

private local instance materialAngleCompact : CompactSpace Real.Angle :=
  CriticalEmbedding.Installation.TerminalHaar.compactAngle

variable (P : Type*) [Fintype P]
  {M K EM HM EK HK : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [TopologicalSpace M] [ChartedSpace HM M] {IM : ModelWithCorners ℝ EM HM}
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  [TopologicalSpace K] [ChartedSpace HK K] {IK : ModelWithCorners ℝ EK HK}
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V E : M → Type*}
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℝ G E]

local notation "Θ" => AngularTorus P
local notation "IT" => 𝓘(ℝ, P → AngleModel)
local notation "FG" => F →L[ℝ] G

private abbrev materialProjection (b : ContMDiffMap IK IM K M ∞) :
    ContMDiffMap (IK.prod IT) IM (K × Θ) M ∞ :=
  ⟨fun z => b z.1, b.contMDiff.comp contMDiff_fst⟩

private local instance materialPullGroup {X : Type*} {D : M → Type*}
    [∀ x, AddCommGroup (D x)] (u : X → M) (s : X) : AddCommGroup ((u *ᵖ D) s) :=
  inferInstanceAs (AddCommGroup (D (u s)))

private local instance materialPullTargetAdd {X : Type*} (u : X → M) (s : X) :
    IsTopologicalAddGroup ((u *ᵖ E) s) :=
  inferInstanceAs (IsTopologicalAddGroup (E (u s)))

private local instance materialPullTargetSMul {X : Type*} (u : X → M) (s : X) :
    ContinuousSMul ℝ ((u *ᵖ E) s) :=
  inferInstanceAs (ContinuousSMul ℝ (E (u s)))

variable (b : ContMDiffMap IK IM K M ∞)

local notation "πM" => materialProjection P b
local notation "VZ" => (πM : K × Θ → M) *ᵖ V
local notation "EZ" => (πM : K × Θ → M) *ᵖ E
local notation "Uslow" => (b : K → M) *ᵖ (fun x => V x →L[ℝ] E x)

private local instance materialSrcFiber : FiberBundle F VZ :=
  FiberBundle.pullback (B' := K × Θ) (F := F) (E := V) πM
private local instance materialSrcVector : VectorBundle ℝ F VZ :=
  VectorBundle.pullback (B' := K × Θ) (𝕜 := ℝ) (F := F) (E := V) πM
private local instance materialTgtFiber : FiberBundle G EZ :=
  FiberBundle.pullback (B' := K × Θ) (F := G) (E := E) πM
private local instance materialTgtVector : VectorBundle ℝ G EZ :=
  VectorBundle.pullback (B' := K × Θ) (𝕜 := ℝ) (F := G) (E := E) πM
private local instance materialSlowFiber : FiberBundle FG Uslow :=
  FiberBundle.pullback (B' := K) (F := FG) (E := fun x => V x →L[ℝ] E x) b

/-- With fixed numerical budgets, one angular sampling table works for every compatible smooth
operator. Its polynomial is smooth in the original Hom atlas and has strictly smaller uniform
error than the tolerance in the prescribed material metrics. -/
theorem exists_smooth_material_polynomial_approximation [CompactSpace K]
    (gV : ContinuousRiemannianMetric F V) (gE : ContinuousRiemannianMetric G E)
    (ε δ B : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hB : 0 ≤ B) :
    ∃ (m : ℕ) (τ : Fin m → Θ)
      (p : Fin m → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ))
      (S : Finset (P → ℤ)),
      (∀ j, (p j).1.support ⊆ S ∧ (p j).2.support ⊆ S) ∧
      (∀ j, ContMDiff IT 𝓘(ℝ, ℝ) ω (torusPolynomial (p j))) ∧
      ∀ (A : (z : K × Θ) → V (b z.1) →L[ℝ] E (b z.1)),
        ContMDiff (IK.prod IT) ((IK.prod IT).prod 𝓘(ℝ, FG)) ∞
          (fun z => TotalSpace.mk' FG (E := fun s => VZ s →L[ℝ] EZ s) z (A z)) →
        let a : (P → ℤ) → (k : K) → V (b k) →L[ℝ] E (b k) := fun n k =>
          ∑ j, (p j).1 n • A (k, τ j)
        let d : (P → ℤ) → (k : K) → V (b k) →L[ℝ] E (b k) := fun n k =>
          ∑ j, (p j).2 n • A (k, τ j)
        let Q : (k : K) → Θ → V (b k) →L[ℝ] E (b k) := fun k θ =>
          ∑ n ∈ S, ((integerRowCharacter n θ).cos • a n k +
            (integerRowCharacter n θ).sin • d n k)
        (∀ n : P → ℤ,
          ContMDiff IK (IK.prod 𝓘(ℝ, FG)) ∞
              (fun k => TotalSpace.mk' FG (E := Uslow) k (a n k)) ∧
            ContMDiff IK (IK.prod 𝓘(ℝ, FG)) ∞
              (fun k => TotalSpace.mk' FG (E := Uslow) k (d n k))) ∧
        ContMDiff (IK.prod IT) ((IK.prod IT).prod 𝓘(ℝ, FG)) ∞
          (fun z : K × Θ => TotalSpace.mk' FG
            (E := fun s => VZ s →L[ℝ] EZ s) z (Q z.1 z.2)) ∧
        (∀ (k : K) (θ : Θ), Q k θ =
          ∑ j, torusPolynomial (p j) θ • A (k, τ j)) ∧
        (letI : RiemannianBundle V := ⟨gV.toRiemannianMetric⟩
         letI : ∀ x, NormedAddCommGroup (V x) := fun x =>
           Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
             (E := V) x
         letI : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
           Bundle.instInnerProductSpaceReal (E := V) x
         letI : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
         letI : ∀ x, NormedAddCommGroup (E x) := fun x =>
           Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
             (E := E) x
         letI : ∀ x, InnerProductSpace ℝ (E x) := fun x =>
           Bundle.instInnerProductSpaceReal (E := E) x
         ∃ r : C(K × Θ, ℝ),
           (∀ z : K × Θ, r z = ‖Q z.1 z.2 - A z‖) ∧
           ((∀ (k : K) (θ : Θ), ‖A (k, θ)‖ ≤ B) →
            (∀ (k : K) (θ θ' : Θ), dist θ' θ < δ →
              ‖A (k, θ') - A (k, θ)‖ ≤ ε / 2) →
            (∀ (k : K) (θ : Θ), ‖Q k θ - A (k, θ)‖ < ε) ∧ ‖r‖ < ε)) := by
  classical
  obtain ⟨m, τ, p, S, hsupport, hval⟩ :=
    ChecksTorusApproximation.sampled_family_frequency_coefficients (P := P) ε δ B hε hδ hB
  refine ⟨m, τ, p, S, hsupport,
    fun j => (contMDiff_integerRowCharacter_and_torusPolynomial P ω).2 (p j), ?_⟩
  intro A hA a d Q
  let Z := K × Θ
  let J := IK.prod IT
  let H := fun x => V x →L[ℝ] E x
  let X : (k : K) → Θ → Uslow k := fun k θ => A (k, θ)
  let πK : ContMDiffMap J IK Z K ∞ := ⟨Prod.fst, contMDiff_fst⟩
  let UZ := (πK : Z → K) *ᵖ Uslow
  let : VectorBundle ℝ FG Uslow :=
    VectorBundle.pullback (B' := K) (𝕜 := ℝ) (F := FG) (E := H) b
  let : FiberBundle FG UZ :=
    FiberBundle.pullback (B' := Z) (F := FG) (E := Uslow) πK
  have hMat : ContMDiff J (IM.prod 𝓘(ℝ, FG)) ∞
      (fun z : Z => TotalSpace.mk' FG (E := H) (b z.1) (A z)) :=
    ((contMDiff_pullback_bundleHom_iff_material_lift (F := F) (G := G) (V := V) (E := E)
      J πM id A).mp hA).2
  have hsample (j : Fin m) : ContMDiff IK (IK.prod 𝓘(ℝ, FG)) ∞
      (fun k => TotalSpace.mk' FG (E := Uslow) k (X k (τ j))) := by
    have hij : ContMDiff IK J ∞ (fun k : K => (k, τ j)) :=
      contMDiff_id.prodMk contMDiff_const
    exact (contMDiff_into_pullback_iff (F := FG) (E := H) IK b _).mpr
      ⟨contMDiff_id, hMat.comp hij⟩
  have hs := ChecksTorusSmoothness.contMDiff_sampled_frequency_sections
    (I := IK) (W := FG) (V := Uslow) τ p S X hsample
  refine ⟨hs.1, ?_⟩
  have hiter : ContMDiff J (J.prod 𝓘(ℝ, FG)) ∞
      (fun z : Z => TotalSpace.mk' FG (E := UZ) z (Q z.1 z.2)) := hs.2
  have hslow : ContMDiff J (IK.prod 𝓘(ℝ, FG)) ∞
      (fun z : Z => TotalSpace.mk' FG (E := Uslow) z.1 (Q z.1 z.2)) :=
    ((contMDiff_into_pullback_iff (F := FG) (E := Uslow) J πK
      (fun z : Z => TotalSpace.mk' FG (E := UZ) z (Q z.1 z.2))).mp hiter).2
  have hQMat : ContMDiff J (IM.prod 𝓘(ℝ, FG)) ∞
      (fun z : Z => TotalSpace.mk' FG (E := H) (b z.1) (Q z.1 z.2)) :=
    ((contMDiff_into_pullback_iff (F := FG) (E := H) J b
      (fun z : Z => TotalSpace.mk' FG (E := Uslow) z.1 (Q z.1 z.2))).mp hslow).2
  let N := fun z : Z => VZ z →L[ℝ] EZ z
  have hQ : ContMDiff J (J.prod 𝓘(ℝ, FG)) ∞
      (fun z : Z => TotalSpace.mk' FG (E := N) z (Q z.1 z.2)) :=
    (contMDiff_pullback_bundleHom_iff_material_lift (F := F) (G := G) (V := V) (E := E)
      J πM id (fun z => Q z.1 z.2)).mpr ⟨contMDiff_id, hQMat⟩
  refine ⟨hQ, ?_⟩
  let R : (z : Z) → V (b z.1) →L[ℝ] E (b z.1) := fun z => Q z.1 z.2 - A z
  have hR : ContMDiff J (J.prod 𝓘(ℝ, FG)) ∞
      (fun z : Z => TotalSpace.mk' FG (E := N) z (R z)) :=
    ContMDiff.sub_section (I := J) (F := FG) (V := N)
      (s := fun z => Q z.1 z.2) (t := A) hQ hA
  have hread := ChecksMaterialOperatorNorm.continuous_material_marked_opNorm_and_difference
    (F := F) (G := G) (V := V) (E := E) b R hR gV gE
  let : RiemannianBundle V := ⟨gV.toRiemannianMetric⟩
  let : ∀ x, NormedAddCommGroup (V x) := fun x =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := V) x
  let : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
    Bundle.instInnerProductSpaceReal (E := V) x
  let : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
  let : ∀ x, NormedAddCommGroup (E x) := fun x =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := E) x
  let : ∀ x, InnerProductSpace ℝ (E x) := fun x =>
    Bundle.instInnerProductSpaceReal (E := E) x
  have hnum := hval K (fun k => V (b k) →L[ℝ] E (b k)) (fun k θ => A (k, θ))
  let r : C(Z, ℝ) := ⟨fun z => ‖R z‖, hread.1⟩
  refine ⟨fun k θ => (hnum k θ).1, r, fun _ => rfl, ?_⟩
  intro hcB heδ
  have herr (k : K) (θ : Θ) : ‖Q k θ - A (k, θ)‖ < ε :=
    (hnum k θ).2 (fun j => hcB k (τ j)) (fun j hj => heδ k θ (τ j) hj)
  refine ⟨herr, (r.norm_lt_iff hε).mpr ?_⟩
  intro z
  change ‖‖R z‖‖ < ε
  rw [Real.norm_of_nonneg (norm_nonneg (R z))]
  exact herr z.1 z.2

/-- Every given smooth material operator on a compact slow base has a finite angular polynomial
with smooth material coefficients and uniform operator-norm error below the requested tolerance. -/
theorem exists_smooth_material_polynomial_of_compact [CompactSpace K]
    (A : (z : K × Θ) → V (b z.1) →L[ℝ] E (b z.1))
    (hA : ContMDiff (IK.prod IT) ((IK.prod IT).prod 𝓘(ℝ, FG)) ∞
      (fun z => TotalSpace.mk' FG (E := fun s => VZ s →L[ℝ] EZ s) z (A z)))
    (gV : ContinuousRiemannianMetric F V) (gE : ContinuousRiemannianMetric G E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (τ : Fin m → Θ)
      (p : Fin m → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ))
      (S : Finset (P → ℤ)),
      let a : (P → ℤ) → (k : K) → V (b k) →L[ℝ] E (b k) := fun n k =>
        ∑ j, (p j).1 n • A (k, τ j)
      let d : (P → ℤ) → (k : K) → V (b k) →L[ℝ] E (b k) := fun n k =>
        ∑ j, (p j).2 n • A (k, τ j)
      let Q : (k : K) → Θ → V (b k) →L[ℝ] E (b k) := fun k θ =>
        ∑ n ∈ S, ((integerRowCharacter n θ).cos • a n k +
          (integerRowCharacter n θ).sin • d n k)
      (∀ j, (p j).1.support ⊆ S ∧ (p j).2.support ⊆ S) ∧
      (∀ j, ContMDiff IT 𝓘(ℝ, ℝ) ω (torusPolynomial (p j))) ∧
      (∀ n : P → ℤ,
        ContMDiff IK (IK.prod 𝓘(ℝ, FG)) ∞
            (fun k => TotalSpace.mk' FG (E := Uslow) k (a n k)) ∧
          ContMDiff IK (IK.prod 𝓘(ℝ, FG)) ∞
            (fun k => TotalSpace.mk' FG (E := Uslow) k (d n k))) ∧
      ContMDiff (IK.prod IT) ((IK.prod IT).prod 𝓘(ℝ, FG)) ∞
        (fun z : K × Θ => TotalSpace.mk' FG
          (E := fun s => VZ s →L[ℝ] EZ s) z (Q z.1 z.2)) ∧
      (∀ (k : K) (θ : Θ), Q k θ =
        ∑ j, torusPolynomial (p j) θ • A (k, τ j)) ∧
      (letI : RiemannianBundle V := ⟨gV.toRiemannianMetric⟩
       letI : ∀ x, NormedAddCommGroup (V x) := fun x =>
         Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
           (E := V) x
       letI : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
         Bundle.instInnerProductSpaceReal (E := V) x
       letI : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
       letI : ∀ x, NormedAddCommGroup (E x) := fun x =>
         Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
           (E := E) x
       letI : ∀ x, InnerProductSpace ℝ (E x) := fun x =>
         Bundle.instInnerProductSpaceReal (E := E) x
       ∃ r : C(K × Θ, ℝ),
         (∀ z : K × Θ, r z = ‖Q z.1 z.2 - A z‖) ∧
         (∀ (k : K) (θ : Θ), ‖Q k θ - A (k, θ)‖ < ε) ∧ ‖r‖ < ε) := by
  classical
  have hread := ChecksMaterialOperatorNorm.continuous_material_marked_opNorm_and_difference
    (F := F) (G := G) (V := V) (E := E) («IT» := IT) b A hA gV gE
  have hbudget :
      (letI : RiemannianBundle V := ⟨gV.toRiemannianMetric⟩
       letI : ∀ x, NormedAddCommGroup (V x) := fun x =>
         Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
           (E := V) x
       letI : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
         Bundle.instInnerProductSpaceReal (E := V) x
       letI : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
       letI : ∀ x, NormedAddCommGroup (E x) := fun x =>
         Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
           (E := E) x
       letI : ∀ x, InnerProductSpace ℝ (E x) := fun x =>
         Bundle.instInnerProductSpaceReal (E := E) x
       ∃ B : ℝ, 0 ≤ B ∧ ∃ δ : ℝ, 0 < δ ∧
         (∀ (k : K) (θ : Θ), ‖A (k, θ)‖ ≤ B) ∧
         (∀ (k : K) (θ θ' : Θ), dist θ' θ < δ →
           ‖A (k, θ') - A (k, θ)‖ ≤ ε / 2)) := by
    let : RiemannianBundle V := ⟨gV.toRiemannianMetric⟩
    let : ∀ x, NormedAddCommGroup (V x) := fun x =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := V) x
    let : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
      Bundle.instInnerProductSpaceReal (E := V) x
    let : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
    let : ∀ x, NormedAddCommGroup (E x) := fun x =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := E) x
    let : ∀ x, InnerProductSpace ℝ (E x) := fun x =>
      Bundle.instInnerProductSpaceReal (E := E) x
    let c : K × Θ → ℝ := fun z => ‖A z‖
    let e : K × (Θ × Θ) → ℝ := fun t => ‖A (t.1, t.2.2) - A (t.1, t.2.1)‖
    have hce : Continuous c ∧ Continuous e ∧ ∀ (k : K) (θ : Θ), e (k, (θ, θ)) = 0 :=
      hread
    obtain ⟨hc, he, hdiag⟩ := hce
    let boundMap : C(K × Θ, ℝ) := ⟨c, hc⟩
    let permuted : C(Θ × (K × Θ), ℝ) :=
      ⟨fun t => e (t.2.1, (t.2.2, t.1)),
       he.comp ((continuous_fst.comp continuous_snd).prodMk
         ((continuous_snd.comp continuous_snd).prodMk continuous_fst))⟩
    let slices : C(Θ, C(K × Θ, ℝ)) := permuted.curry
    have hhalf : 0 < ε / 2 := half_pos hε
    refine ⟨‖boundMap‖, norm_nonneg _, slices.modulus (ε / 2) hhalf, slices.modulus_pos, ?_, ?_⟩
    · intro k θ
      exact boundMap.apply_le_norm (k, θ)
    · intro k θ θ' hd
      have hdist : dist (e (k, (θ, θ'))) (e (k, (θ, θ))) < ε / 2 :=
        (ContinuousMap.dist_apply_le_dist (f := slices θ') (g := slices θ) (k, θ)).trans_lt
          (slices.dist_lt_of_dist_lt_modulus (ε / 2) hhalf hd)
      have hn : 0 ≤ e (k, (θ, θ')) := by
        change 0 ≤ ‖A (k, θ') - A (k, θ)‖
        exact norm_nonneg (A (k, θ') - A (k, θ))
      have he' : e (k, (θ, θ')) < ε / 2 := by
        simpa only [hdiag k θ, Real.dist_0_eq_abs, abs_of_nonneg hn] using hdist
      exact he'.le
  obtain ⟨B, hB, δ, hδ, hbound, hnear⟩ := hbudget
  obtain ⟨m, τ, p, S, hsupport, hω, hall⟩ :=
    exists_smooth_material_polynomial_approximation (F := F) (G := G) (V := V) (E := E)
      P b gV gE ε δ B hε hδ hB
  obtain ⟨hcoeff, hQ, hsample, hnum⟩ := hall A hA
  obtain ⟨r, hr, hfin⟩ := hnum
  exact ⟨m, τ, p, S, hsupport, hω, hcoeff, hQ, hsample, r, hr, hfin hbound hnear⟩

private theorem material_kernel_half_floor
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (U : Submodule ℝ X) (A Q : X →L[ℝ] Y) (D : Y →L[ℝ] U)
    (κ : ℝ) (hκ : 0 < κ)
    (hp : ∀ y w, inner ℝ (D y) w = inner ℝ y (A (w : X)))
    (hf : ∀ y, κ * ‖y‖ ≤ ‖D y‖)
    (he : ‖Q - A‖ < κ / 2) :
    (∀ y, (κ / 2) * ‖y‖ ≤ ‖(Q.comp U.subtypeL).adjoint y‖) ∧
      Function.Surjective (Q.comp U.subtypeL) := by
  let C : U →L[ℝ] Y := A.comp U.subtypeL
  let N : U →L[ℝ] Y := Q.comp U.subtypeL
  have hD : D = C.adjoint := (ContinuousLinearMap.eq_adjoint_iff D C).mpr hp
  let adj := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := U) (F := Y)
  have hd : ‖C.adjoint - N.adjoint‖ ≤ κ / 2 := calc
    ‖C.adjoint - N.adjoint‖ = ‖adj (C - N)‖ := by rw [map_sub]
    _ = ‖C - N‖ := adj.norm_map _
    _ = ‖(A - Q).comp U.subtypeL‖ :=
      congrArg (fun L : U →L[ℝ] Y => ‖L‖) (ContinuousLinearMap.sub_comp A Q U.subtypeL).symm
    _ ≤ ‖A - Q‖ * ‖U.subtypeL‖ := (A - Q).opNorm_comp_le _
    _ ≤ ‖A - Q‖ := mul_le_of_le_one_right (norm_nonneg _) U.norm_subtypeL_le
    _ ≤ κ / 2 := by rw [norm_sub_rev A Q]; exact he.le
  have lower (y : Y) : (κ / 2) * ‖y‖ ≤ ‖N.adjoint y‖ := by
    have h := GlobalEmbedding.Paper.linear_map_lower_bound_perturbation
      C.adjoint N.adjoint κ (κ / 2) (fun v => hD ▸ hf v) hd y
    rwa [show κ - κ / 2 = κ / 2 by ring] at h
  have hi : Function.Injective N.adjoint := by
    intro y y' hy
    apply sub_eq_zero.mp
    by_contra h
    have hn : (κ / 2) * ‖y - y'‖ ≤ 0 := by
      simpa only [map_sub, hy, sub_self, norm_zero] using lower (y - y')
    exact (not_lt_of_ge hn) (mul_pos (half_pos hκ) (norm_pos_iff.mpr h))
  have hGram : Function.Injective (N.comp N.adjoint).toLinearMap :=
    N.self_comp_adjoint_injective_iff.mpr hi
  have ontoGram : Function.Surjective (N.comp N.adjoint).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hGram
  refine ⟨lower, ?_⟩
  intro y
  obtain ⟨u, hu⟩ := ontoGram y
  exact ⟨N.adjoint u, hu⟩

/-- A smooth material polynomial approximates the original family while retaining half of its
given adjoint lower bound on every held kernel. Its restriction there, and the full operator,
are both surjective. -/
theorem exists_smooth_material_polynomial_with_kernel_adjoint_floor [CompactSpace K]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : (z : K × Θ) → V (b z.1) →L[ℝ] E (b z.1))
    (hA : ContMDiff (IK.prod IT) ((IK.prod IT).prod 𝓘(ℝ, FG)) ∞
      (fun z => TotalSpace.mk' FG (E := fun s => VZ s →L[ℝ] EZ s) z (A z)))
    (gV : ContinuousRiemannianMetric F V) (gE : ContinuousRiemannianMetric G E)
    (H : (z : K × Θ) → V (b z.1) →L[ℝ] W)
    (D : (z : K × Θ) → E (b z.1) →L[ℝ] (H z).ker)
    (hpair : ∀ (z : K × Θ) (y : E (b z.1)) (w : (H z).ker),
      gV.inner (b z.1) (D z y).val w.val = gE.inner (b z.1) y (A z w.val))
    (κ : ℝ) (hκ : 0 < κ)
    (hfloor : ∀ (z : K × Θ) (y : E (b z.1)),
      κ * Real.sqrt (gE.inner (b z.1) y y) ≤
        Real.sqrt (gV.inner (b z.1) (D z y).val (D z y).val)) :
    ∃ (m : ℕ) (τ : Fin m → Θ)
      (p : Fin m → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ))
      (S : Finset (P → ℤ)),
      let a : (P → ℤ) → (k : K) → V (b k) →L[ℝ] E (b k) := fun n k =>
        ∑ j, (p j).1 n • A (k, τ j)
      let d : (P → ℤ) → (k : K) → V (b k) →L[ℝ] E (b k) := fun n k =>
        ∑ j, (p j).2 n • A (k, τ j)
      let Q : (k : K) → Θ → V (b k) →L[ℝ] E (b k) := fun k θ =>
        ∑ n ∈ S, ((integerRowCharacter n θ).cos • a n k +
          (integerRowCharacter n θ).sin • d n k)
      (∀ j, (p j).1.support ⊆ S ∧ (p j).2.support ⊆ S) ∧
      (∀ j, ContMDiff IT 𝓘(ℝ, ℝ) ω (torusPolynomial (p j))) ∧
      (∀ n : P → ℤ,
        ContMDiff IK (IK.prod 𝓘(ℝ, FG)) ∞
            (fun k => TotalSpace.mk' FG (E := Uslow) k (a n k)) ∧
          ContMDiff IK (IK.prod 𝓘(ℝ, FG)) ∞
            (fun k => TotalSpace.mk' FG (E := Uslow) k (d n k))) ∧
      ContMDiff (IK.prod IT) ((IK.prod IT).prod 𝓘(ℝ, FG)) ∞
        (fun z : K × Θ => TotalSpace.mk' FG
          (E := fun s => VZ s →L[ℝ] EZ s) z (Q z.1 z.2)) ∧
      (∀ (k : K) (θ : Θ), Q k θ =
        ∑ j, torusPolynomial (p j) θ • A (k, τ j)) ∧
      (letI : RiemannianBundle V := ⟨gV.toRiemannianMetric⟩
       letI : ∀ x, NormedAddCommGroup (V x) := fun x =>
         Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
           (E := V) x
       letI : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
         Bundle.instInnerProductSpaceReal (E := V) x
       letI : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
       letI : ∀ x, NormedAddCommGroup (E x) := fun x =>
         Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
           (E := E) x
       letI : ∀ x, InnerProductSpace ℝ (E x) := fun x =>
         Bundle.instInnerProductSpaceReal (E := E) x
       letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
       letI : ∀ x, FiniteDimensional ℝ (E x) := fun x => VectorBundle.finiteDimensional ℝ G E x
       let N : (z : K × Θ) → (H z).ker →L[ℝ] E (b z.1) :=
         fun z => (Q z.1 z.2).comp (H z).ker.subtypeL
       ∃ r : C(K × Θ, ℝ),
         (∀ z : K × Θ, r z = ‖Q z.1 z.2 - A z‖) ∧
         (∀ (k : K) (θ : Θ), ‖Q k θ - A (k, θ)‖ < κ / 2) ∧ ‖r‖ < κ / 2 ∧
         ∀ (z : K × Θ), (∀ y : E (b z.1),
           (κ / 2) * Real.sqrt (gE.inner (b z.1) y y) ≤
             Real.sqrt (gV.inner (b z.1) ((N z).adjoint y).val ((N z).adjoint y).val)) ∧
           Function.Surjective (N z) ∧ Function.Surjective (Q z.1 z.2)) := by
  classical
  obtain ⟨m, τ, p, S, h⟩ :=
    exists_smooth_material_polynomial_of_compact (F := F) (G := G) (V := V) (E := E)
      P b A hA gV gE (κ / 2) (half_pos hκ)
  refine ⟨m, τ, p, S, ?_⟩
  intro a d Q
  obtain ⟨hs, hω, hcoeff, hQ, hsample, hnum⟩ := h
  refine ⟨hs, hω, hcoeff, hQ, hsample, ?_⟩
  let : RiemannianBundle V := ⟨gV.toRiemannianMetric⟩
  let : ∀ x, NormedAddCommGroup (V x) := fun x =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := V) x
  let : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
    Bundle.instInnerProductSpaceReal (E := V) x
  let : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
  let : ∀ x, NormedAddCommGroup (E x) := fun x =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := E) x
  let : ∀ x, InnerProductSpace ℝ (E x) := fun x =>
    Bundle.instInnerProductSpaceReal (E := E) x
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let : ∀ x, FiniteDimensional ℝ (E x) := fun x => VectorBundle.finiteDimensional ℝ G E x
  let N (z : K × Θ) : (H z).ker →L[ℝ] E (b z.1) := (Q z.1 z.2).comp (H z).ker.subtypeL
  obtain ⟨r, hr, hpoint, hsup⟩ := hnum
  refine ⟨r, hr, hpoint, hsup, ?_⟩
  intro z
  have old (y : E (b z.1)) : κ * ‖y‖ ≤ ‖D z y‖ := by
    rw [norm_eq_sqrt_real_inner y, norm_eq_sqrt_real_inner (D z y)]
    exact hfloor z y
  obtain ⟨hl, onto⟩ := material_kernel_half_floor
    (H z).ker (A z) (Q z.1 z.2) (D z) κ hκ (hpair z) old (hpoint z.1 z.2)
  refine ⟨?_, onto, ?_⟩
  · intro y
    have h' : (κ / 2) * ‖y‖ ≤ ‖(N z).adjoint y‖ := hl y
    rw [norm_eq_sqrt_real_inner y, norm_eq_sqrt_real_inner ((N z).adjoint y)] at h'
    exact h'
  · intro y
    obtain ⟨w, hw⟩ := onto y
    exact ⟨w.val, hw⟩

end CriticalEmbedding.NewBatch05
