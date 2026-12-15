import CriticalEmbedding.Feedback.FreshRadialRegisteredProfiles
import CriticalEmbedding.Feedback.FreshRadialSameChart

noncomputable section
open scoped NNReal
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Qn" => CriticalEmbedding.E k
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ
open Metric
open scoped Matrix.Norms.Elementwise

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {Z₀ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
local notation "Idx" => Fin n
local notation "HN" => Matrix (Fin n) (Fin n) ℂ
local notation "Wide" => Fin n → Matrix κ (Fin n) ℂ
local notation "EndS" => (S →L[ℝ] S)
local notation "Mark" => (Matrix (Fin n) (Fin n) ℂ × StrongDual ℝ X)

/-- Put the actual normalized columns on the *same* joint chart as
the physical metric estimate. No slot-dependent price is taken here. -/
theorem freshRadial_chart_profiles {ι₀ : Type*} [Fintype ι₀]
    (basis₀ : Module.Basis ι₀ ℝ S) (ambient : ℝ) (pa : 0 ≤ ambient)
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (marks : Set Mark) (closed : IsCompact marks)
    (symmetric : ∀ y ∈ marks, y.1.transpose = y.1)
    (positive : ∀ y ∈ marks, (phaseImaginaryWeight y.1).PosDef)
    (χ : X → ℝ) (cχ : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ)
    (η : X → ℝ) (cη : HasCompactSupport η) (sη : ContDiff ℝ ∞ η)
    (met : S ≃L[ℝ] StrongDual ℝ S) (positiveMet : ∀ q:S, q≠0 → 0<met q q)
    (Mrow R_B A₀ L₁ ρ : ℝ) (an : 0 ≤ A₀) (rp : 0 < ρ)
    (J s : ℕ)
    (K : Set Z) (ck : IsCompact K)
    (H : Z → HN) (A V₀ : Z → Wide)
    (R : Z → Matrix Idx κ ℂ) (Left : Z → Matrix (Fin 2) κ ℂ)
    (B : Z → Idx → ℂ) (U : Z → Matrix Idx (Fin 2) ℂ)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) K)
    (hA : ∀ i a j,ContDiffOn ℝ ∞ (fun z => A z i a j) K)
    (hV : ∀ i a j,ContDiffOn ℝ ∞ (fun z => V₀ z i a j) K)
    (hR : ∀ i a,ContDiffOn ℝ ∞ (fun z => R z i a) K)
    (hL : ∀ a i,ContDiffOn ℝ ∞ (fun z => Left z a i) K)
    (hB : ∀ i,ContDiffOn ℝ ∞ (fun z => B z i) K)
    (hU : ∀ i a,ContDiffOn ℝ ∞ (fun z => U z i a) K)
    (pos : ∀ z ∈ K,(twoColumnGram (U z)).PosDef)
    (reserve : ∀ z ∈ K,∀ u ≤ 3*s+n,∀ v ≤ 3*s+n,
      ((u:ℝ)+1)*spectralPlus (gramCross (U z)) (gramDet (U z))+
        ((v:ℝ)+1)*spectralMinus (gramCross (U z)) (gramDet (U z)) ≠ 0) :
    ∃ rate > (0:ℝ), ∃ price : ℝ≥0,
      ∀ {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
      (N : NormalMeanChart S k F e σ), N.stress=j → N.metric = (fun _ => met) →
      ∀ {o : X} (c : KernelAtlasChart N.row (N.row o).ker o),
      c.domain ⊆ N.domain →
      ∀ (basis : Module.Basis κ ℝ (N.row o).ker),
      let G := F ∘ (e.symm : X → M)
      let str := fun _ : X => ContinuousLinearMap.id ℝ Qn
      Module.finrank ℝ S = Module.finrank ℝ (CriticalEmbedding.E k) + n →
      (∀ y ∈ N.domain, Injective (fderiv ℝ G y)) →
      ∀ (T : OrdinaryRecursionMaterial N c Z₀)
        {τ : Type*} [Fintype τ] [DecidableEq τ] (probe : Matrix τ κ ℂ)
        (cols : Matrix Idx τ ℂ) (p : Z₀) (hd : p ∈ T.domain),
      let vs := T.history basis probe cols s p hd
      let W := T.coframe p hd
      let z := T.center p
      let B₀ := nativeRoot (T.hessian p)
      let material := (T.arrays basis p).inCoframe W B₀
      (T.hessian p, T.frequency p) ∈ marks →
      (∀ y ∈ (T.symbol basis p).mulVecLin.range,
        T.symbol basis p *ᵥ (OrdinaryRecursionMaterial.sectionAt T basis probe cols p *ᵥ y) = y) →
      (∃ h ∈ K, whitenedHessian (T.hessian p) = H h ∧
        spatialEntries material.carrier (W z) = A h ∧
        (fun i => material.direction i (W z)) = V₀ h ∧
        OrdinaryRecursionMaterial.sectionAt T basis probe cols p = R h ∧
        T.left basis p = Left h ∧ nativeRightColumn (T.rightMark p) = B h ∧
        T.projected basis p = U h) →
      (∀ a, ‖c.inclusion z (basis a)‖ ≤ A₀) →
      ∀ (Ω : Set X), Convex ℝ Ω → Ω ⊆ c.domain → z ∈ Ω →
      ∀ (d b : Pos), (b:ℝ) ≤ 1 → (d:ℝ) ≤ b →
      WeightedJetBound (J+1+s) b Ω (fderiv ℝ N.row) Mrow →
      (∀ y ∈ Ω, ∃ J₀ : Qn →L[ℝ] S, (N.row y).comp J₀ = ContinuousLinearMap.id ℝ Qn ∧
        ‖J₀‖ ≤ R_B) →
      ∀ scale : ℝ, scale ≠ 0 →
      (∀ y ∈ Ω, ∀ v : X, ρ*‖v‖ ≤ ‖scale • fderiv ℝ G y v‖) →
      ForcingJet (J+1+s+1) b N.domain Ω (scale • fderiv ℝ G) L₁ →
      ∀ (O : Set X), IsOpen O → Ω ⊆ O →
      (∀ a, ForcingJet J b O Ω (fun x => nativeAmbientRows basis₀ N.stress σ G N.frame str x a) ambient) →
      (∀ a i, ForcingJet J b O Ω (fun x => (b:ℝ)^2 *
        (homogeneousStress N.stress G (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) x
          (nativeAmbientRows basis₀ N.stress σ G N.frame str x a) + tangentialReceiver σ G x a i)) ambient) →
      ∀ gate ∈ Icc (0:ℝ) 1, ∀ {cell : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} (i : ℕ ⊕ ℕ)
        (P : PositiveForwardMaterial cell i N.stress σ G N.frame str (T.hessian p) (T.sample p hd).2.2.1
          (T.sample p hd).2.2.2.2.1 (T.frequency p) vs χ η gate z d), P.placed.body ⊆ Ω →
      ∀ y : X,
      ForcingJet J ⟨1,one_pos⟩ univ {y} (fun x => GaussianPrimary.envelope x • P.placed.realShape x)
        ((price:ℝ)*Real.exp (-rate*‖y‖^2)) ∧
      ForcingJet J ⟨1,one_pos⟩ univ {y} (fun x => GaussianPrimary.envelope x • P.placed.imagShape x)
        ((price:ℝ)*Real.exp (-rate*‖y‖^2)) := by
  have sh (i j : Idx) : ContDiffOn ℝ ∞ (fun y : Mark => y.1 i j) marks :=
    (show ContDiff ℝ ∞ (fun y : Mark => y.1 i j) by fun_prop).contDiffOn
  obtain ⟨cf,cm,_,_,back,_,_,_,frame⟩ :=
    native_compact_coframe_prices marks marks (Subset.refl _) closed Prod.fst Prod.snd sh
      continuousOn_snd symmetric positive
  obtain ⟨P,pn,normal⟩ :=
    exists_graph_projection_price (n:=n) (k:=k) met positiveMet Mrow R_B (J+1+s)
  obtain ⟨C₀,hC,A₁,ha,hist⟩ :=
    FreshTable.chart_history_price (M:=M) (k:=k) (Z₀:=Z₀)
      j _ _ cf cm back P A₀ L₁ ρ pn an rp (J+1) s K ck H A V₀ R Left B U
      hH hA hV hR hL hB hU pos reserve
  obtain ⟨D₁,maxD⟩ := cf.exists_bound_of_continuousOn
    (f:=ContinuousLinearMap.smulRightL ℝ X X)
    (ContinuousLinearMap.smulRightL ℝ X X).continuous.continuousOn
  obtain ⟨rate,pr,fee,profiles⟩ :=
    FreshRadialWindow.registered_profiles (k:=k) (L:=L) (M:=M) basis₀ j marks closed Prod.fst
      symmetric positive sh χ cχ sχ η cη sη J s A₁ ambient D₁ ha pa
  refine ⟨rate,pr,fee,?_⟩
  intro F e σ N same fixed o c sub basis G str balance imm T τ _ _ probe cols p hd vs W z
    B₀ material hmark eq₀ mem ib Ω convex inside hz d b b1 db raw right scale sn lower fj
    O op inO rows heads gate live cell i packet body y
  subst j
  have original : Ω ⊆ N.domain := inside.trans sub
  obtain ⟨up,diff⟩ := normal b b1 N fixed Ω original raw right
  have proj : WeightedJetBound (J+1+s) b Ω (graphMaterialProjection N) P :=
    ⟨up.1,fun r hr => up.2 r (Nat.le_succ_of_le hr)⟩
  have member (x : X) (hx : x ∈ Ω) :=
    hist N rfl c sub basis balance imm T probe cols p hd eq₀ mem
      ⟨_,hmark,rfl⟩ ⟨_,hmark,rfl⟩ (frame _ hmark).1 ib x Ω original
      (fun _ ht => convex.add_smul_sub_mem hz hx ht) d b b1 proj diff scale sn lower fj
  exact profiles _ hmark b d db b1 gate live vs (member z hz).1 σ G N.frame str O Ω op inO
    rows heads (T.frequency p) (maxD _ ⟨_,hmark,rfl⟩) i z packet body
    (fun x hx => (member x (body hx)).2.2.2) y

#print axioms freshRadial_chart_profiles
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
