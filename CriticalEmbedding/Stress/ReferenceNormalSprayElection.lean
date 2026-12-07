import CriticalEmbedding.Stress.ReferenceNormalSprayIncidence
import CriticalEmbedding.Stress.ReferenceNormalSprayLocalKernelChart
import CriticalEmbedding.Coefficients.Continuation.CommonElection

open Manifold GlobalEmbedding.Paper MeasureTheory Set
open scoped ContDiff InnerProductSpace BigOperators

namespace CriticalEmbedding.Stress

variable {E H M Y Z ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [Fintype ι] [Countable κ] {N : ℕ}
  {X : κ → Type*} {T : κ → Type*} {W : κ → Type*} {F : κ → Type*}
  [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)] [∀ k, FiniteDimensional ℝ (X k)]
  [∀ k, NormedAddCommGroup (T k)] [∀ k, NormedSpace ℝ (T k)] [∀ k, FiniteDimensional ℝ (T k)]
  [∀ k, NormedAddCommGroup (W k)] [∀ k, InnerProductSpace ℝ (W k)] [∀ k, FiniteDimensional ℝ (W k)]
  [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℝ (F k)]

local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "Amb" => EuclideanSpace ℝ (Fin N)
local notation "Raw" => (ι → D₄ →L[ℝ] Amb)

/-- One tuple of raw coefficients in any nonempty open region avoids every prescribed
kernel-graph equality on its marked chart and witness domain. All charts evaluate
the same spray and both readings at that tuple. -/
theorem referenceNormalSprayGlobalFamily_exists_avoiding_countable_kernelGraph_incidence
    (f : M → Amb) (π : Y → M) (R χ : ι → Y → ℝ) (A : ι → Y → D₄ →L[ℝ] Amb)
    (slow : Z → Y) (angle : Z → ι → Real.Angle) (r₀ r₁ : ι → Real.Angle → D₄)
    (mark : ∀ k, X k → Z) (τ : ∀ k, X k → ι → W k →L[ℝ] ℝ)
    (ν : ∀ k, X k → Amb →L[ℝ] F k) (p₀ : ∀ k, Raw × X k)
    (P : Set Raw) (hP : IsOpen P) (hne : P.Nonempty) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let C := fun k (p : Raw × X k) ↦ ∑ i : ι, (τ k p.2 i).smulRight
      (ν k p.2 (Ω p.1 (slow (mark k p.2)) i (r₀ i (angle (mark k p.2) i))))
    let B := fun k ↦ C k (p₀ k)
    ∀ hB : ∀ k, Function.Surjective (B k),
      let J := fun k ↦ (B k).ker →L[ℝ] (B k).kerᗮ
      let Ψ := fun k (p : Raw × X k) ↦
        (supportedRankKernelGraph (B k) (hB k) (C k p),
         fun i ↦ ν k p.2 (Ω p.1 (slow (mark k p.2)) i (r₁ i (angle (mark k p.2) i))))
      ∀ D : ∀ k, Set (Raw × X k), (∀ k, IsOpen (D k)) →
        (∀ k, ContDiffOn ℝ ∞ (Ψ k) (D k)) →
        (∀ k p, p ∈ D k → Function.Surjective (fderiv ℝ (fun b ↦ Ψ k (b, p.2)) p.1)) →
        ∀ Oγ : ∀ k, Set ((ι → F k) × (X k × T k)), (∀ k, IsOpen (Oγ k)) →
        ∀ γ : ∀ k, (ι → F k) × (X k × T k) → J k, (∀ k, ContDiffOn ℝ ∞ (γ k) (Oγ k)) →
        (∀ k, Module.finrank ℝ (X k) + Module.finrank ℝ (T k) < Module.finrank ℝ (J k)) →
        ∃ q ∈ P, ∀ k (x : X k) (t : T k), (q, x) ∈ D k →
          ((Ψ k (q, x)).2, x, t) ∈ Oγ k →
          (Ψ k (q, x)).1 ≠ γ k ((Ψ k (q, x)).2, x, t) := by
  classical
  intro Ω C B hB J Ψ D hD hs hv Oγ hO γ hγ hdim
  let e : Raw ≃L[ℝ] (Fin (Module.finrank ℝ Raw) → ℝ) :=
    (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv
  let bad := fun k ↦ (fun w : Raw × (X k × T k) ↦ e w.1) '' {w |
    (w.1, w.2.1) ∈ D k ∧ ((Ψ k (w.1, w.2.1)).2, w.2) ∈ Oγ k ∧
    (Ψ k (w.1, w.2.1)).1 = γ k ((Ψ k (w.1, w.2.1)).2, w.2)}
  have hbad (k : κ) : volume (bad k) = 0 :=
    referenceNormalSprayGlobalFamily_kernelGraph_incidence_projection_null
      (I := I) f π R χ A slow (mark k) angle r₀ r₁ (τ k) (ν k) (p₀ k)
      (hB k) (D k) (hD k) (hs k) (hv k) (Oγ k) (hO k) (γ k) (hγ k) (hdim k)
  have hopen : IsOpen (e '' P) := e.toHomeomorph.isOpenMap P hP
  obtain ⟨v, hvP, hav⟩ :=
    CriticalEmbedding.Coefficients.Continuation.existsAvoidingCountableNull
      (e '' P) (hopen.measure_pos volume (hne.image e)) bad hbad
  obtain ⟨q, hq, rfl⟩ := hvP
  refine ⟨q, hq, ?_⟩
  intro k x t hDqx hOqxt heq
  exact hav k ⟨(q, x, t), ⟨hDqx, hOqxt, heq⟩, rfl⟩

end CriticalEmbedding.Stress

namespace CriticalEmbedding.Stress

open scoped BigOperators

universe u v w uY vY wY uι uX uZ uV uW

variable {E : Type u} {H : Type v} {M : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {EY : Type uY} {HY : Type vY} {Y : Type wY}
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
  {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℝ X] {Z : Type uZ}
  {V : Y → Type uV} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℝ (V y)]
  {W : Type uW} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ι : Type uι} [Fintype ι] {N k : ℕ}

local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "Cols" n:arg => (D₄ →L[ℝ] EuclideanSpace ℝ (Fin n))
local notation "Raw" i:arg n:arg => (i → Cols n)

/-- Count the projections of the witness sheets on the chosen charts, then
use the resulting single null set for the choice on each smaller open set. -/
private theorem elect_of_projected_sheets
    {Q X ι : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [Countable ι] {n : ℕ}
    {F J : ι → Type*} (e : Q ≃L[ℝ] (Fin n → ℝ)) (P : Set Q) (O : Set X)
    (patch : ι → Set (Q × X)) (hcov : (⋃ a, patch a) = P ×ˢ O)
    (Ψ : (a : ι) → Q × X → J a × F a) (physical : Q × X → Prop)
    (L : ι → Set ℕ) (T : (a : ι) → L a → Type*)
    (Oγ : (a : ι) → (j : L a) → Set (F a × (X × T a j)))
    (γ : (a : ι) → (j : L a) → F a × (X × T a j) → J a)
    (hsheet : ∀ a j, volume ((fun v : Q × (X × T a j) ↦ e v.1) '' {v |
      (v.1, v.2.1) ∈ patch a ∧ ((Ψ a (v.1, v.2.1)).2, v.2) ∈ Oγ a j ∧
      (Ψ a (v.1, v.2.1)).1 = γ a j ((Ψ a (v.1, v.2.1)).2, v.2)}) = 0)
    (hcover : ∀ a p, p ∈ patch a → physical p → ∃ (j : L a) (t : T a j),
      ((Ψ a p).2, p.2, t) ∈ Oγ a j ∧ (Ψ a p).1 = γ a j ((Ψ a p).2, p.2, t)) :
    volume ((fun p : Q × X ↦ e p.1) '' {p | p ∈ P ×ˢ O ∧ physical p}) = 0 ∧
      ∀ P' : Set Q, P' ⊆ P → IsOpen P' → P'.Nonempty →
        ∃ q ∈ P', ∀ x ∈ O, ¬ physical (q, x) := by
  let piece (w : (a : ι) × L a) := (fun v : Q × (X × T w.1 w.2) ↦ e v.1) '' {v |
    (v.1, v.2.1) ∈ patch w.1 ∧ ((Ψ w.1 (v.1, v.2.1)).2, v.2) ∈ Oγ w.1 w.2 ∧
    (Ψ w.1 (v.1, v.2.1)).1 = γ w.1 w.2 ((Ψ w.1 (v.1, v.2.1)).2, v.2)}
  let projected := (fun p : Q × X ↦ e p.1) '' {p | p ∈ P ×ˢ O ∧ physical p}
  have hnull : volume projected = 0 := by
    refine measure_mono_null (t := ⋃ w, piece w) ?_ (measure_iUnion_null (fun w ↦ hsheet w.1 w.2))
    rintro v ⟨p, ⟨hp, hb⟩, rfl⟩
    have hx : p ∈ ⋃ a, patch a := hcov.symm ▸ hp
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    obtain ⟨j, t, ht, he⟩ := hcover a p ha hb
    exact mem_iUnion.2 ⟨⟨a, j⟩, ⟨(p.1, p.2, t), ⟨ha, ht, he⟩, rfl⟩⟩
  refine ⟨hnull, ?_⟩
  intro P' hP' ho hne
  have hopen : IsOpen (e '' P') := e.toHomeomorph.isOpenMap P' ho
  obtain ⟨v, hv, havoid⟩ := CriticalEmbedding.Coefficients.Continuation.existsAvoidingCountableNull
    (e '' P') (hopen.measure_pos volume (hne.image e)) (fun _ : Unit ↦ projected) (fun _ ↦ hnull)
  obtain ⟨q, hq, rfl⟩ := hv
  exact ⟨q, hq, fun x hx hb ↦ havoid () ⟨(q, x), ⟨⟨hP' hq, hx⟩, hb⟩, rfl⟩⟩

/-- The single-sheet incidence theorem is applied before specializing the two
coordinate spaces to an actual held kernel and a moving normal fiber. -/
private theorem elect_from_spray_charts
    {c : Type*} [Countable c] {Wc Fc : c → Type*} [FiniteDimensional ℝ X]
    [∀ a, NormedAddCommGroup (Wc a)] [∀ a, InnerProductSpace ℝ (Wc a)]
    [∀ a, FiniteDimensional ℝ (Wc a)]
    [∀ a, NormedAddCommGroup (Fc a)] [∀ a, InnerProductSpace ℝ (Fc a)]
    (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M) (R χ : ι → Y → ℝ) (A : ι → Y → Cols N)
    (slow : Z → Y) (mark : X → Z) (angle : Z → ι → Real.Angle) (r r₁ : ι → Real.Angle → D₄)
    (τ : (a : c) → X → ι → Wc a →L[ℝ] ℝ) (ν : (a : c) → EuclideanSpace ℝ (Fin N) →L[ℝ] Fc a)
    (p₀ : c → Raw ι N × X) (P : Set (Raw ι N)) (O : Set X)
    (patch : c → Set (Raw ι N × X)) (hcov : (⋃ a, patch a) = P ×ˢ O) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let C : (a : c) → Raw ι N × X → Wc a →L[ℝ] Fc a := fun a p ↦ ∑ i, (τ a p.2 i).smulRight
      (ν a (Ω p.1 (slow (mark p.2)) i (r i (angle (mark p.2) i))))
    let B := fun a : c ↦ C a (p₀ a)
    ∀ hB : ∀ a, Function.Surjective (B a),
      let Ψ := fun (a : c) (p : Raw ι N × X) ↦
        (supportedRankKernelGraph (B a) (hB a) (C a p),
          fun i ↦ ν a (Ω p.1 (slow (mark p.2)) i (r₁ i (angle (mark p.2) i))))
      (∀ a, IsOpen (patch a)) → (∀ a, ContDiffOn ℝ ∞ (Ψ a) (patch a)) →
      (∀ a p, p ∈ patch a → Function.Surjective (fderiv ℝ (fun b ↦ Ψ a (b, p.2)) p.1)) →
      ∀ (physical : Raw ι N × X → Prop) (L : c → Set ℕ) (m : (a : c) → L a → ℕ),
        let T := fun (a : c) (j : L a) ↦ Fin (m a j) → ℝ
        ∀ Oγ : (a : c) → (j : L a) → Set ((ι → Fc a) × (X × T a j)), (∀ a j, IsOpen (Oγ a j)) →
          ∀ γ : (a : c) → (j : L a) → (ι → Fc a) × (X × T a j) →
              ((B a).ker →L[ℝ] (B a).kerᗮ), (∀ a j, ContDiffOn ℝ ∞ (γ a j) (Oγ a j)) →
            (∀ a j, Module.finrank ℝ X + m a j < Module.finrank ℝ ((B a).ker →L[ℝ] (B a).kerᗮ)) →
            (∀ a p, p ∈ patch a → physical p → ∃ (j : L a) (t : T a j),
              ((Ψ a p).2, p.2, t) ∈ Oγ a j ∧ (Ψ a p).1 = γ a j ((Ψ a p).2, p.2, t)) →
            let e : Raw ι N ≃L[ℝ] (Fin (Module.finrank ℝ (Raw ι N)) → ℝ) :=
              (Module.finBasis ℝ (Raw ι N)).equivFun.toContinuousLinearEquiv
            volume ((fun p : Raw ι N × X ↦ e p.1) '' {p | p ∈ P ×ˢ O ∧ physical p}) = 0 ∧
              ∀ P' : Set (Raw ι N), P' ⊆ P → IsOpen P' → P'.Nonempty →
                ∃ q ∈ P', ∀ x ∈ O, ¬ physical (q, x) := by
  intro Ω C B hB Ψ hopen hs hv physical L m T Oγ hOγ γ hγ hdim hcover e
  refine elect_of_projected_sheets e P O patch hcov Ψ physical L T Oγ γ ?_ hcover
  intro a j
  refine referenceNormalSprayGlobalFamily_kernelGraph_incidence_projection_null
    (I := I) f π R χ A slow mark angle r r₁ (τ a) (fun _ ↦ ν a) (p₀ a) (hB a)
    (patch a) (hopen a) (hs a) (hv a) (Oγ a j) (hOγ a j) (γ a j) (hγ a j) ?_
  simpa only [T, Module.finrank_fin_fun] using hdim a j

set_option maxHeartbeats 2000000 in
/-- On a geometric countable cover, parametrizations of the physical bad fibers
give a null raw projection and one simultaneous choice on every smaller open region. -/
theorem referenceNormalSprayGlobalFamily_geometric_bad_projection_null_and_election
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M) (R χ : ι → Y → ℝ)
    (A : ι → Y → Cols N)
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hinj : ∀ m, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f m))
    (hΩs : ContMDiff (𝓘(ℝ, Raw ι N).prod IY) 𝓘(ℝ, Raw ι N) ∞
      (fun p : Raw ι N × Y ↦ referenceNormalSprayGlobalFamily (I := I) f π R χ A p.1 p.2))
    (hΩn : ∀ q y i u, referenceNormalSprayGlobalFamily (I := I) f π R χ A q y i u ∈
      normalSpace (I := I) f (π y))
    (slow : Z → Y) (mark : X → Z) (O : Set X) (hO : IsOpen O)
    (hslow : ContMDiffOn 𝓘(ℝ, X) IY ∞ (slow ∘ mark) O)
    (ha : ContMDiffOn 𝓘(ℝ, X) I ∞ (fun x ↦ π (slow (mark x))) O)
    (held : (z : Z) → V (slow z) →ₗ[ℝ] (Fin k → ℝ))
    (row : (z : Z) → ι → V (slow z) →ₗ[ℝ] ℝ)
    (s : ∀ x, x ∈ O → V (slow (mark x)) ≃L[ℝ] W)
    (Bm : X → W →L[ℝ] EuclideanSpace ℝ (Fin k)) (ρ : X → ι → W →L[ℝ] ℝ)
    (hBm : ContDiffOn ℝ ∞ Bm O) (hρ : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ ρ x i) O)
    (hBh : ∀ x (hx : x ∈ O) v, Bm x (s x hx v) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm (held (mark x) v))
    (hρh : ∀ x (hx : x ∈ O) i v, ρ x i (s x hx v) = row (mark x) i v)
    (angle : Z → ι → Real.Angle) (r r₁ : ι → Real.Angle → D₄)
    (hr : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ r i (angle (mark x) i)) O)
    (hr₁ : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ r₁ i (angle (mark x) i)) O)
    (hdetect : ∀ x ∈ O, ∀ w : (held (mark x)).ker,
      (∀ i, Phase1.restrictedRow slow held row (mark x) i w = 0) → w = 0)
    (P : Set (Raw ι N)) (hP : IsOpen P) :
    let Host : Set (Raw ι N × X) := P ×ˢ O
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let familyAt := fun (q : Raw ι N) y i ↦
      ((Ω q y i).codRestrict (normalSpace (I := I) f (π y)) (hΩn q y i)).toLinearMap
    let S : X → Submodule ℝ (EuclideanSpace ℝ (Fin N)) := fun x ↦ normalSpace (I := I) f (π (slow (mark x)))
    let d := fun x i ↦ ![r i (angle (mark x) i), r₁ i (angle (mark x) i)]
    let G := fun (x : X) (q : Raw ι N) (i : ι) (j : Fin 2) ↦
      (⟨Ω q (slow (mark x)) i (d x i j), hΩn q (slow (mark x)) i (d x i j)⟩ : S x)
    (∀ p ∈ Host, Function.Surjective (held (mark p.2))) →
    (∀ p ∈ Host, Function.Surjective
      (Phase1.compression slow held row (familyAt p.1) angle r (mark p.2))) →
    (∀ q ∈ P, ∀ x ∈ O, HasFDerivAt (G x) (fderiv ℝ (G x) q) q ∧
      Function.Surjective (fderiv ℝ (G x) q)) →
    ∃ c : Set (↥Host), c.Countable ∧ ∃ patch : c → Set (Raw ι N × X),
      (⋃ i : c, patch i) = Host ∧
      ∃ (U : c → Set X) (hU : ∀ i, U i ⊆ O)
        (J : (i : c) → X → (Bm i.1.1.2).ker →L[ℝ] W)
        (eW : (i : c) → ∀ x, x ∈ U i → (Bm i.1.1.2).ker ≃L[ℝ] (held (mark x)).ker)
        (eS : (i : c) → ∀ x, x ∈ U i → S x ≃L[ℝ] S i.1.1.2),
        (∀ i, IsOpen (U i) ∧ i.1.1.2 ∈ U i ∧ ContDiffOn ℝ ∞ (J i) (U i) ∧
          (∀ x (hx : x ∈ U i) w, s x (hU i hx) (eW i x hx w : V (slow (mark x))) = J i x w) ∧
          ∀ x (hx : x ∈ U i) (v : S x),
            (S i.1.1.2).orthogonalProjectionOnto (v : EuclideanSpace ℝ (Fin N)) = eS i x hx v) ∧
        let τ : (a : c) → X → ι → (Bm a.1.1.2).ker →L[ℝ] ℝ := fun a x i ↦ (ρ x i).comp (J a x)
        let ν : (a : c) → EuclideanSpace ℝ (Fin N) →L[ℝ] S a.1.1.2 :=
          fun a ↦ (S a.1.1.2).orthogonalProjectionOnto
        let C : (a : c) → Raw ι N × X → (Bm a.1.1.2).ker →L[ℝ] S a.1.1.2 := fun a p ↦ ∑ i, (τ a p.2 i).smulRight
          (ν a (Ω p.1 (slow (mark p.2)) i (r i (angle (mark p.2) i))))
        let B : (a : c) → (Bm a.1.1.2).ker →L[ℝ] S a.1.1.2 := fun a ↦ C a a.1.1
        ∃ hB : ∀ a, Function.Surjective (B a),
          let Ψ : (a : c) → Raw ι N × X → ((B a).ker →L[ℝ] (B a).kerᗮ) × (ι → S a.1.1.2) :=
            fun a p ↦ (supportedRankKernelGraph (B a) (hB a) (C a p),
              fun i ↦ ν a (Ω p.1 (slow (mark p.2)) i (r₁ i (angle (mark p.2) i))))
          ∃ hDU : ∀ a, patch a ⊆ P ×ˢ U a,
            (∀ a, ContDiffOn ℝ ∞ (C a) (univ ×ˢ U a) ∧ IsOpen (patch a) ∧ a.1.1 ∈ patch a ∧
              (∀ p ∈ patch a, (supportedKernelRightBlock
                (supportedRankKernelChartOperator (B a) (hB a) (C a p))).IsInvertible) ∧
              ContDiffOn ℝ ∞ (Ψ a) (patch a) ∧
              (∀ p ∈ patch a, let Fp := fun b : Raw ι N ↦ Ψ a (b, p.2)
                HasFDerivAt Fp (fderiv ℝ Fp p.1) p.1 ∧ Function.Surjective (fderiv ℝ Fp p.1)) ∧
              ∀ p (hp : p ∈ patch a), ((supportedKernelParametrization (B a) (hB a) (C a p)).range).map
                (eW a p.2 (hDU a hp).2).toLinearMap =
                Phase1.signedKernel slow held row (familyAt p.1) angle r (mark p.2)) ∧
            ∀ bad : (z : Z) → Submodule ℝ (held z).ker →
                (ι → normalSpace (I := I) f (π (slow z))) → Prop,
              let physical := fun p : Raw ι N × X ↦ bad (mark p.2)
                (Phase1.signedKernel slow held row (familyAt p.1) angle r (mark p.2))
                (fun i ↦ familyAt p.1 (slow (mark p.2)) i (r₁ i (angle (mark p.2) i)))
              ∀ (L : c → Set ℕ) (m : (a : c) → L a → ℕ),
                let T := fun (a : c) (j : L a) ↦ Fin (m a j) → ℝ
                ∀ Oγ : (a : c) → (j : L a) → Set ((ι → S a.1.1.2) × (X × T a j)),
                  (∀ a j, IsOpen (Oγ a j)) →
                  ∀ γ : (a : c) → (j : L a) → (ι → S a.1.1.2) × (X × T a j) →
                      ((B a).ker →L[ℝ] (B a).kerᗮ),
                    (∀ a j, ContDiffOn ℝ ∞ (γ a j) (Oγ a j)) →
                    (∀ a j, Module.finrank ℝ X + m a j <
                      Module.finrank ℝ ((B a).ker →L[ℝ] (B a).kerᗮ)) →
                    (∀ a p, p ∈ patch a → physical p → ∃ (j : L a) (t : T a j),
                      ((Ψ a p).2, p.2, t) ∈ Oγ a j ∧
                      (Ψ a p).1 = γ a j ((Ψ a p).2, p.2, t)) →
                    let e : Raw ι N ≃L[ℝ] (Fin (Module.finrank ℝ (Raw ι N)) → ℝ) :=
                      (Module.finBasis ℝ (Raw ι N)).equivFun.toContinuousLinearEquiv
                    volume ((fun p : Raw ι N × X ↦ e p.1) '' {p | p ∈ Host ∧ physical p}) = 0 ∧
                      ∀ P' : Set (Raw ι N), P' ⊆ P → IsOpen P' → P'.Nonempty →
                        ∃ q ∈ P', ∀ x ∈ O, ¬ physical (q, x) := by
  classical
  intro Host Ω familyAt S d G hheld hphysical hG
  have hcharts :=
    referenceNormalSprayGlobalFamily_exists_countable_geometric_submersive_signedKernel_charts
      (I := I) (IY := IY) f π R χ A hf hinj hΩs hΩn slow mark O hO hslow ha
      held row s Bm ρ hBm hρ hBh hρh angle r r₁ hr hr₁ hdetect P hP hheld hphysical hG
  refine Exists.elim hcharts (fun c hcdata ↦ ?_)
  have hc := hcdata.1
  refine Exists.elim hcdata.2 (fun patch hpdata ↦ ?_)
  have hgood := hpdata.1
  have hcov := hpdata.2
  letI : Countable c := hc.to_subtype
  refine (Classical.axiomOfChoice hgood).elim (fun U hUdata ↦ ?_)
  refine (Classical.axiomOfChoice (fun a ↦ (hUdata a).2.2)).elim (fun hU hlocal ↦ ?_)
  refine (Classical.axiomOfChoice hlocal).elim (fun J hheldChart ↦ ?_)
  refine (Classical.axiomOfChoice hheldChart).elim (fun eW hnormalChart ↦ ?_)
  refine (Classical.axiomOfChoice hnormalChart).elim (fun eS hdata ↦ ?_)
  refine (Classical.axiomOfChoice (fun a ↦ (hdata a).2.2.2)).elim (fun hB hBdata ↦ ?_)
  refine (Classical.axiomOfChoice (fun a ↦ (hBdata a).2)).elim (fun hDU hchart ↦ ?_)
  refine ⟨c, hc, patch, hcov, U, hU, J, eW, eS, ?_, ?_⟩
  · intro a
    exact ⟨(hUdata a).1, (hUdata a).2.1, (hdata a).1, (hdata a).2.1, (hdata a).2.2.1⟩
  intro τ ν C B
  refine ⟨hB, ?_⟩
  intro Ψ
  refine ⟨hDU, fun a ↦ ⟨(hBdata a).1, hchart a⟩, ?_⟩
  intro bad physical
  exact elect_from_spray_charts (I := I) (Wc := fun a : c ↦ (Bm a.1.1.2).ker)
    (Fc := fun a : c ↦ S a.1.1.2) f π R χ A slow mark angle r r₁ τ ν (fun a ↦ a.1.1)
    P O patch hcov hB (fun a ↦ (hchart a).1) (fun a ↦ (hchart a).2.2.2.1)
    (fun a p hp ↦ ((hchart a).2.2.2.2.1 p hp).2) physical

/-- Each chart contributes its null projection in one parameter coordinate system.
The coverage of the actual marks is what permits a single global election. -/
private theorem elect_marks_of_local_sheets
    {Q Z κ BPred : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [Countable κ] {n : ℕ}
    {Xa : κ → Type*} (e : Q ≃L[ℝ] (Fin n → ℝ)) (P : Set Q) (O : (b : κ) → Set (Xa b))
    (mark : (b : κ) → Xa b → Z) (hatlas : ∀ z, ∃ b, ∃ x ∈ O b, mark b x = z)
    (physical : BPred → Q → Z → Prop) (geom : κ → (BPred → Prop) → Prop)
    (hlocal : ∀ b, ∃ covered, geom b covered ∧ ∀ bad, covered bad →
      volume ((fun p : Q × Xa b ↦ e p.1) '' {p | p ∈ P ×ˢ O b ∧ physical bad p.1 (mark b p.2)}) = 0) :
    ∃ covered : κ → BPred → Prop, (∀ b, geom b (covered b)) ∧
      ∀ bad, (∀ b, covered b bad) →
        volume ((fun p : Q × Z ↦ e p.1) '' {p | p.1 ∈ P ∧ physical bad p.1 p.2}) = 0 ∧
        ∀ P' : Set Q, P' ⊆ P → IsOpen P' → P'.Nonempty →
          ∃ q ∈ P', ∀ z, ¬ physical bad q z := by
  refine (Classical.axiomOfChoice hlocal).elim (fun covered hc ↦ ?_)
  refine ⟨covered, fun b ↦ (hc b).1, ?_⟩
  intro bad hpaid
  let chartBad (b : κ) := (fun p : Q × Xa b ↦ e p.1) ''
    {p | p ∈ P ×ˢ O b ∧ physical bad p.1 (mark b p.2)}
  let total := (fun p : Q × Z ↦ e p.1) '' {p | p.1 ∈ P ∧ physical bad p.1 p.2}
  have hnull : volume total = 0 := by
    refine measure_mono_null (t := ⋃ b, chartBad b) ?_
      (measure_iUnion_null (fun b ↦ (hc b).2 bad (hpaid b)))
    rintro v ⟨⟨q, z⟩, ⟨hq, hb⟩, rfl⟩
    obtain ⟨b, x, hx, rfl⟩ := hatlas z
    exact mem_iUnion.2 ⟨b, ⟨(q, x), ⟨⟨hq, hx⟩, hb⟩, rfl⟩⟩
  refine ⟨hnull, ?_⟩
  intro P' hP' ho hne
  have hop : IsOpen (e '' P') := e.toHomeomorph.isOpenMap P' ho
  obtain ⟨v, hv, havoid⟩ := CriticalEmbedding.Coefficients.Continuation.existsAvoidingCountableNull
    (e '' P') (hop.measure_pos volume (hne.image e)) (fun _ : Unit ↦ total) (fun _ ↦ hnull)
  obtain ⟨q, hq, rfl⟩ := hv
  exact ⟨q, hq, fun z hb ↦ havoid () ⟨(q, z), ⟨hP' hq, hb⟩, rfl⟩⟩

set_option maxHeartbeats 2000000 in
/-- A countable atlas of the actual mark space elects one raw parameter for all
marks. Each chosen local geometry characterizes its required sheet coverage. -/
theorem referenceNormalSprayGlobalFamily_allMarks_bad_projection_null_and_election
    {κ : Type*} [Countable κ] {Xa : κ → Type*} {Wa : κ → Type*}
    [∀ b, NormedAddCommGroup (Xa b)] [∀ b, NormedSpace ℝ (Xa b)]
    [∀ b, FiniteDimensional ℝ (Xa b)] [∀ b, NormedAddCommGroup (Wa b)]
    [∀ b, InnerProductSpace ℝ (Wa b)] [∀ b, FiniteDimensional ℝ (Wa b)]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M) (R χ : ι → Y → ℝ)
    (A : ι → Y → Cols N)
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hinj : ∀ m, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f m))
    (hΩs : ContMDiff (𝓘(ℝ, Raw ι N).prod IY) 𝓘(ℝ, Raw ι N) ∞
      (fun p : Raw ι N × Y ↦ referenceNormalSprayGlobalFamily (I := I) f π R χ A p.1 p.2))
    (hΩn : ∀ q y i u, referenceNormalSprayGlobalFamily (I := I) f π R χ A q y i u ∈
      normalSpace (I := I) f (π y))
    (slow : Z → Y) (mark : (b : κ) → Xa b → Z) (O : (b : κ) → Set (Xa b))
    (hO : ∀ b, IsOpen (O b)) (hatlas : ∀ z, ∃ b, ∃ x ∈ O b, mark b x = z)
    (hslow : ∀ b, ContMDiffOn 𝓘(ℝ, Xa b) IY ∞ (slow ∘ mark b) (O b))
    (ha : ∀ b, ContMDiffOn 𝓘(ℝ, Xa b) I ∞ (fun x ↦ π (slow (mark b x))) (O b))
    (held : (z : Z) → V (slow z) →ₗ[ℝ] (Fin k → ℝ)) (row : (z : Z) → ι → V (slow z) →ₗ[ℝ] ℝ)
    (s : (b : κ) → ∀ x, x ∈ O b → V (slow (mark b x)) ≃L[ℝ] Wa b)
    (Bm : (b : κ) → Xa b → Wa b →L[ℝ] EuclideanSpace ℝ (Fin k))
    (ρ : (b : κ) → Xa b → ι → Wa b →L[ℝ] ℝ)
    (hBm : ∀ b, ContDiffOn ℝ ∞ (Bm b) (O b))
    (hρ : ∀ b i, ContDiffOn ℝ ∞ (fun x ↦ ρ b x i) (O b))
    (hBh : ∀ b x (hx : x ∈ O b) v, Bm b x (s b x hx v) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm (held (mark b x) v))
    (hρh : ∀ b x (hx : x ∈ O b) i v, ρ b x i (s b x hx v) = row (mark b x) i v)
    (angle : Z → ι → Real.Angle) (r r₁ : ι → Real.Angle → D₄)
    (hr : ∀ b i, ContDiffOn ℝ ∞ (fun x ↦ r i (angle (mark b x) i)) (O b))
    (hr₁ : ∀ b i, ContDiffOn ℝ ∞ (fun x ↦ r₁ i (angle (mark b x) i)) (O b))
    (hdetect : ∀ b x, x ∈ O b → ∀ w : (held (mark b x)).ker,
      (∀ i, Phase1.restrictedRow slow held row (mark b x) i w = 0) → w = 0)
    (P : Set (Raw ι N)) (hP : IsOpen P) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let familyAt := fun (q : Raw ι N) y i ↦
      ((Ω q y i).codRestrict (normalSpace (I := I) f (π y)) (hΩn q y i)).toLinearMap
    let S := fun z : Z ↦ normalSpace (I := I) f (π (slow z))
    let d := fun z i ↦ ![r i (angle z i), r₁ i (angle z i)]
    let G := fun (z : Z) (q : Raw ι N) (i : ι) (j : Fin 2) ↦
      (⟨Ω q (slow z) i (d z i j), hΩn q (slow z) i (d z i j)⟩ : S z)
    (∀ q ∈ P, ∀ z, Function.Surjective (held z)) →
    (∀ q ∈ P, ∀ z, Function.Surjective (Phase1.compression slow held row (familyAt q) angle r z)) →
    (∀ q ∈ P, ∀ z, HasFDerivAt (G z) (fderiv ℝ (G z) q) q ∧
      Function.Surjective (fderiv ℝ (G z) q)) →
    let BadPred := (z : Z) → Submodule ℝ (held z).ker → (ι → S z) → Prop
    let Physical := fun (bad : BadPred) (q : Raw ι N) (z : Z) ↦
      bad z (Phase1.signedKernel slow held row (familyAt q) angle r z)
        (fun i ↦ familyAt q (slow z) i (r₁ i (angle z i)))
    let Geom := fun (b : κ) (covered : BadPred → Prop) ↦
      let Host := P ×ˢ O b
      ∃ c : Set (↥Host), c.Countable ∧ ∃ patch : c → Set (Raw ι N × (Xa b)),
        (⋃ i : c, patch i) = Host ∧
        ∃ (U : c → Set (Xa b)) (hU : ∀ i, U i ⊆ (O b))
          (J : (i : c) → (Xa b) → (Bm b i.1.1.2).ker →L[ℝ] (Wa b))
          (eW : (i : c) → ∀ x, x ∈ U i → (Bm b i.1.1.2).ker ≃L[ℝ] (held (mark b x)).ker)
          (eS : (i : c) → ∀ x, x ∈ U i → S (mark b x) ≃L[ℝ] S (mark b i.1.1.2)),
          (∀ i, IsOpen (U i) ∧ i.1.1.2 ∈ U i ∧ ContDiffOn ℝ ∞ (J i) (U i) ∧
            (∀ x (hx : x ∈ U i) w, s b x (hU i hx) (eW i x hx w : V (slow (mark b x))) = J i x w) ∧
            ∀ x (hx : x ∈ U i) (v : S (mark b x)),
              (S (mark b i.1.1.2)).orthogonalProjectionOnto (v : EuclideanSpace ℝ (Fin N)) = eS i x hx v) ∧
          let τ : (a : c) → (Xa b) → ι → (Bm b a.1.1.2).ker →L[ℝ] ℝ := fun a x i ↦ (ρ b x i).comp (J a x)
          let ν : (a : c) → EuclideanSpace ℝ (Fin N) →L[ℝ] S (mark b a.1.1.2) :=
            fun a ↦ (S (mark b a.1.1.2)).orthogonalProjectionOnto
          let C : (a : c) → Raw ι N × (Xa b) → (Bm b a.1.1.2).ker →L[ℝ] S (mark b a.1.1.2) := fun a p ↦ ∑ i, (τ a p.2 i).smulRight
            (ν a (Ω p.1 (slow (mark b p.2)) i (r i (angle (mark b p.2) i))))
          let B : (a : c) → (Bm b a.1.1.2).ker →L[ℝ] S (mark b a.1.1.2) := fun a ↦ C a a.1.1
          ∃ hB : ∀ a, Function.Surjective (B a),
            let Ψ : (a : c) → Raw ι N × (Xa b) → ((B a).ker →L[ℝ] (B a).kerᗮ) × (ι → S (mark b a.1.1.2)) :=
              fun a p ↦ (supportedRankKernelGraph (B a) (hB a) (C a p),
                fun i ↦ ν a (Ω p.1 (slow (mark b p.2)) i (r₁ i (angle (mark b p.2) i))))
            ∃ hDU : ∀ a, patch a ⊆ P ×ˢ U a,
              (∀ a, ContDiffOn ℝ ∞ (C a) (univ ×ˢ U a) ∧ IsOpen (patch a) ∧ a.1.1 ∈ patch a ∧
                (∀ p ∈ patch a, (supportedKernelRightBlock
                  (supportedRankKernelChartOperator (B a) (hB a) (C a p))).IsInvertible) ∧
                ContDiffOn ℝ ∞ (Ψ a) (patch a) ∧
                (∀ p ∈ patch a, let Fp := fun b : Raw ι N ↦ Ψ a (b, p.2)
                  HasFDerivAt Fp (fderiv ℝ Fp p.1) p.1 ∧ Function.Surjective (fderiv ℝ Fp p.1)) ∧
                ∀ p (hp : p ∈ patch a), ((supportedKernelParametrization (B a) (hB a) (C a p)).range).map
                  (eW a p.2 (hDU a hp).2).toLinearMap =
                  Phase1.signedKernel slow held row (familyAt p.1) angle r (mark b p.2)) ∧
              ∀ bad : BadPred, covered bad ↔
                ∃ (L : c → Set ℕ) (m : (a : c) → L a → ℕ),
                  let T := fun (a : c) (j : L a) ↦ Fin (m a j) → ℝ
                  ∃ (Oγ : (a : c) → (j : L a) → Set ((ι → S (mark b a.1.1.2)) × (Xa b × T a j)))
                    (γ : (a : c) → (j : L a) → (ι → S (mark b a.1.1.2)) × (Xa b × T a j) →
                      ((B a).ker →L[ℝ] (B a).kerᗮ)),
                    (∀ a j, IsOpen (Oγ a j)) ∧ (∀ a j, ContDiffOn ℝ ∞ (γ a j) (Oγ a j)) ∧
                    (∀ a j, Module.finrank ℝ (Xa b) + m a j <
                      Module.finrank ℝ ((B a).ker →L[ℝ] (B a).kerᗮ)) ∧
                    ∀ a p, p ∈ patch a → Physical bad p.1 (mark b p.2) → ∃ (j : L a) (t : T a j),
                      ((Ψ a p).2, p.2, t) ∈ Oγ a j ∧ (Ψ a p).1 = γ a j ((Ψ a p).2, p.2, t)
    let e : Raw ι N ≃L[ℝ] (Fin (Module.finrank ℝ (Raw ι N)) → ℝ) :=
      (Module.finBasis ℝ (Raw ι N)).equivFun.toContinuousLinearEquiv
    ∃ covered : κ → BadPred → Prop, (∀ b, Geom b (covered b)) ∧
      ∀ bad, (∀ b, covered b bad) →
        volume ((fun p : Raw ι N × Z ↦ e p.1) '' {p | p.1 ∈ P ∧ Physical bad p.1 p.2}) = 0 ∧
          ∀ P' : Set (Raw ι N), P' ⊆ P → IsOpen P' → P'.Nonempty →
            ∃ q ∈ P', ∀ z, ¬ Physical bad q z := by
  classical
  intro Ω familyAt S d G hheld hphysical hG BadPred Physical Geom e
  refine elect_marks_of_local_sheets e P O mark hatlas Physical Geom ?_
  intro b
  have hg := referenceNormalSprayGlobalFamily_geometric_bad_projection_null_and_election
    (I := I) (IY := IY) f π R χ A hf hinj hΩs hΩn slow (mark b) (O b) (hO b) (hslow b) (ha b)
    held row (s b) (Bm b) (ρ b) (hBm b) (hρ b) (hBh b) (hρh b) angle r r₁ (hr b) (hr₁ b)
    (hdetect b) P hP (fun p hp ↦ hheld p.1 hp.1 (mark b p.2))
    (fun p hp ↦ hphysical p.1 hp.1 (mark b p.2)) (fun q hq x _ ↦ hG q hq (mark b x))
  refine hg.elim (fun c hc ↦ ?_)
  refine hc.2.elim (fun patch hp ↦ ?_)
  refine hp.2.elim (fun U hu ↦ ?_)
  refine hu.elim (fun hU hJ ↦ ?_)
  refine hJ.elim (fun J hew ↦ ?_)
  refine hew.elim (fun eW hes ↦ ?_)
  refine hes.elim (fun eS hgeom ↦ ?_)
  let τ := fun (a : c) (x : Xa b) i ↦ (ρ b x i).comp (J a x)
  let ν := fun a : c ↦ (S (mark b a.1.1.2)).orthogonalProjectionOnto
  let C := fun (a : c) (p : Raw ι N × Xa b) ↦ ∑ i, (τ a p.2 i).smulRight
    (ν a (Ω p.1 (slow (mark b p.2)) i (r i (angle (mark b p.2) i))))
  let B := fun a : c ↦ C a a.1.1
  refine hgeom.2.elim (fun hB hψ ↦ ?_)
  let Ψ := fun (a : c) (p : Raw ι N × Xa b) ↦
    (supportedRankKernelGraph (B a) (hB a) (C a p),
      fun i ↦ ν a (Ω p.1 (slow (mark b p.2)) i (r₁ i (angle (mark b p.2) i))))
  refine hψ.elim (fun hDU hall ↦ ?_)
  let covers := fun (bad : BadPred) ↦ ∃ (L : c → Set ℕ) (m : (a : c) → L a → ℕ),
    let T := fun (a : c) (j : L a) ↦ Fin (m a j) → ℝ
    ∃ (Oγ : (a : c) → (j : L a) → Set ((ι → S (mark b a.1.1.2)) × (Xa b × T a j)))
      (γ : (a : c) → (j : L a) → (ι → S (mark b a.1.1.2)) × (Xa b × T a j) →
        ((B a).ker →L[ℝ] (B a).kerᗮ)),
      (∀ a j, IsOpen (Oγ a j)) ∧ (∀ a j, ContDiffOn ℝ ∞ (γ a j) (Oγ a j)) ∧
      (∀ a j, Module.finrank ℝ (Xa b) + m a j < Module.finrank ℝ ((B a).ker →L[ℝ] (B a).kerᗮ)) ∧
      ∀ a p, p ∈ patch a → Physical bad p.1 (mark b p.2) → ∃ (j : L a) (t : T a j),
        ((Ψ a p).2, p.2, t) ∈ Oγ a j ∧ (Ψ a p).1 = γ a j ((Ψ a p).2, p.2, t)
  refine ⟨covers, ?_, ?_⟩
  · exact ⟨c, hc.1, patch, hp.1, U, hU, J, eW, eS, hgeom.1, hB, hDU, hall.1, fun _ ↦ Iff.rfl⟩
  · intro bad hcov
    refine Exists.elim hcov (fun L hm ↦ ?_)
    refine hm.elim (fun m ho ↦ ?_)
    refine ho.elim (fun Oγ hγ ↦ ?_)
    refine hγ.elim (fun γ hg ↦ ?_)
    exact (hall.2 bad L m Oγ hg.1 γ hg.2.1 hg.2.2.1 hg.2.2.2).1

end CriticalEmbedding.Stress
