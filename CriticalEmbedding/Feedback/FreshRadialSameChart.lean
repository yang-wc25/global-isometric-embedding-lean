import CriticalEmbedding.Feedback.FreshRadialAmbientDual
import CriticalEmbedding.Feedback.FreshRadialForwardMaterial
import CriticalEmbedding.Convergence.PhysicalReachedGraphProjection

noncomputable section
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
set_option synthInstance.maxSize 1800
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

private theorem freshRadial_forcing_to_slot
    {J m : ℕ} (le : J ≤ m) {v b : Pos} (vb : (v:ℝ) ≤ b)
    {U : Set X} {A : X → EndS} {price : ℝ}
    (smooth : ContDiffOn ℝ ∞ A U)
    (paid : WeightedJetBound m b U A price) :
    ForcingJet J v U U A price := by
  refine ⟨smooth,smooth.of_le (by simp),paid.1,?_⟩
  intro k hk x hx
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le vb k)
    (norm_nonneg _)) (paid.2 k (hk.trans le) x hx)

private theorem freshRadial_at_slot {J : ℕ} {v : Pos}
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {U : Set X} {A : X → E₀} {price : ℝ} {x : X} (hx : x ∈ U)
    (jet : ForcingJet J v U U A price) :
    ForcingJet J v U {x} A price :=
  ⟨jet.smooth,jet.budget.1,jet.budget.2.1,fun k hk y hy =>
    jet.budget.2.2 k hk y (singleton_subset_iff.mpr hx hy)⟩

/-- A single price for an entire chart family. All compact inputs,
including the projected two-column matrices and the *actual* section
matrices, must be provided before the installation. The factor |σ| is
exhibited separately, so the real source projection at the same σ can
cancel it without invoking a late smallness threshold. -/
theorem freshRadial_same_chart
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (marks : Set Mark) (closed : IsCompact marks)
    (symmetric : ∀ y ∈ marks, y.1.transpose = y.1)
    (positive : ∀ y ∈ marks, (phaseImaginaryWeight y.1).PosDef)
    (χ : X → ℝ) (cχ : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ)
    (oneχ : ∀ y, ‖y‖ < 1 → χ y = 1)
    (met : S ≃L[ℝ] StrongDual ℝ S) (positiveMet : ∀ q:S, q≠0 → 0<met q q)
    (Mrow R_B A₀ L₁ ρ : ℝ) (an : 0 ≤ A₀) (rp : 0 < ρ)
    (J s L₀ : ℕ)
    (K : Set Z) (ck : IsCompact K)
    (H : Z → HN) (A V₀ : Z → Wide)
    (R : Z → Matrix Idx κ ℂ) (L : Z → Matrix (Fin 2) κ ℂ)
    (B : Z → Idx → ℂ) (U : Z → Matrix Idx (Fin 2) ℂ)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) K)
    (hA : ∀ i a j,ContDiffOn ℝ ∞ (fun z => A z i a j) K)
    (hV : ∀ i a j,ContDiffOn ℝ ∞ (fun z => V₀ z i a j) K)
    (hR : ∀ i a,ContDiffOn ℝ ∞ (fun z => R z i a) K)
    (hL : ∀ a i,ContDiffOn ℝ ∞ (fun z => L z a i) K)
    (hB : ∀ i,ContDiffOn ℝ ∞ (fun z => B z i) K)
    (hU : ∀ i a,ContDiffOn ℝ ∞ (fun z => U z i a) K)
    (pos : ∀ z ∈ K,(twoColumnGram (U z)).PosDef)
    (reserve : ∀ z ∈ K,∀ u ≤ 3*s+n,∀ v ≤ 3*s+n,
      ((u:ℝ)+1)*spectralPlus (gramCross (U z)) (gramDet (U z))+
        ((v:ℝ)+1)*spectralMinus (gramCross (U z)) (gramDet (U z)) ≠ 0) :
    ∃ radius > (0:ℝ), ∃ rate > (0:ℝ), ∃ price ≥ (0:ℝ),
      ∀ {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
      (N : NormalMeanChart S k F e σ), N.stress=j → N.metric = (fun _ => met) →
      ∀ {o : X} (c : KernelAtlasChart N.row (N.row o).ker o),
      c.domain ⊆ N.domain →
      ∀ (basis : Module.Basis κ ℝ (N.row o).ker) (α : ℝ), σ ≠ 0 →
      let G := F ∘ (e.symm : X → M)
      let str := fun _ : X => ContinuousLinearMap.id ℝ Qn
      PhysicalShapeRowSource σ α G N.frame str N.domain →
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
        T.left basis p = L h ∧ nativeRightColumn (T.rightMark p) = B h ∧
        T.projected basis p = U h) →
      ‖c.coordinates‖ ≤ 1 → ‖c.inclusion z‖ ≤ 2 →
      (∀ a, ‖(basis.coord a).toContinuousLinearMap‖ ≤ 2) →
      (∀ a, ‖c.inclusion z (basis a)‖ ≤ A₀) →
      ∀ (Ω : Set X), IsOpen Ω → Convex ℝ Ω → Ω ⊆ c.domain → z ∈ Ω →
      (∀ y ∈ Ω, ‖y-z‖ ≤ radius) →
      ∀ (v d b : Pos), (b:ℝ) ≤ 1 → (d:ℝ) ≤ b → (v:ℝ) ≤ (d:ℝ)^2 →
      WeightedJetBound (J+s) b Ω (fderiv ℝ N.row) Mrow →
      (∀ y ∈ Ω, ∃ J₀ : Qn →L[ℝ] S, (N.row y).comp J₀ = ContinuousLinearMap.id ℝ Qn ∧
        ‖J₀‖ ≤ R_B) →
      ∀ scale : ℝ, scale ≠ 0 →
      (∀ y ∈ Ω, ∀ v : X, ρ*‖v‖ ≤ ‖scale • fderiv ℝ G y v‖) →
      ForcingJet (J+s+1) b N.domain Ω (scale • fderiv ℝ G) L₁ →
      ∀ gate ∈ Icc (0:ℝ) 1, ∀ x ∈ Ω, ∀ (im : Bool) (u w : X),
      let channel := physicalCutChannel χ (T.hessian p) (T.sample p hd).2.2.1
        (T.sample p hd).2.2.2.2.1 (T.frequency p) z d gate vs im
      let position := reconstructedPosition N.stress σ G channel N.frame str
      ForcingJet J v Ω {x} (primaryMetricVariation G position u w)
        (|σ| * price * ‖N.stress.symm (symmetricSquareProduct X u w)‖ *
          ((d:ℝ)^3 * (((d:ℝ)/(b:ℝ))^s+gate^(L₀+1))) *
            Real.exp (-rate*‖siteOffset d x z‖^2)) := by
  have sh (i j : Idx) : ContDiffOn ℝ ∞ (fun y : Mark => y.1 i j) marks :=
    (show ContDiff ℝ ∞ (fun y : Mark => y.1 i j) by fun_prop).contDiffOn
  obtain ⟨cf,cm,_,_,back,_,_,_,frame⟩ :=
    native_compact_coframe_prices marks marks (Subset.refl _) closed Prod.fst Prod.snd sh
      continuousOn_snd symmetric positive
  obtain ⟨P,pn,normal⟩ :=
    exists_graph_projection_price (n:=n) (k:=k) met positiveMet Mrow R_B (J+s)
  obtain ⟨Q,qn,rieszPrice⟩ := exists_material_projection_prices (n:=n) (k:=k)
    (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (fun q hq => real_inner_self_pos.mpr hq)
    Mrow R_B (J+s)
  obtain ⟨C₀,hC,A₁,ha,hist⟩ :=
    FreshTable.chart_history_price (M:=M) (k:=k) (Z₀:=Z₀)
      j _ _ cf cm back P A₀ L₁ ρ pn an rp J s K ck H A V₀ R L B U
      hH hA hV hR hL hB hU pos reserve
  obtain ⟨D₀,hD,dual⟩ := freshRadial_dual_early (n:=n) (M:=M) (k:=k) (S:=S) (κ:=κ)
    J P Q pn qn
  obtain ⟨rate,hr,constant,hp,pay⟩ := freshRadial_prepaid_stress (M:=M) (k:=k)
    κ j marks marks (Subset.refl _) closed Prod.fst Prod.snd sh continuousOn_snd
      symmetric positive χ cχ sχ oneχ J s L₀
  let price := C₀*D₀*A₁ + Q*A₁
  have nn : 0 ≤ price := by dsimp [price]; positivity
  refine ⟨(1/4)/(1+P),by positivity,rate,hr,price*constant,mul_nonneg nn hp.le,?_⟩
  intro F e σ N eq fixed o c sub basis α nz G str phys balance imm T τ _ _ probe cols p hd vs W z
    B₀ material hmark eq₀ mem co inc lb ib Ω op convex inside hz tiny v d b b1 db fast
    raw right scale sn lower fj gate hgate x hx im u w channel position
  have original : Ω ⊆ N.domain := inside.trans sub
  obtain ⟨up,diff⟩ := normal b b1 N fixed Ω original raw right
  have proj : WeightedJetBound (J+s) b Ω (graphMaterialProjection N) P :=
    ⟨up.1,fun j hj => up.2 j (Nat.le_succ_of_le hj)⟩
  have riesz : WeightedJetBound (J+s+1) b Ω (graphRieszProjection N) Q :=
    (rieszPrice b b1 N.domain Ω N.openDomain original N.row (fun y hy => N.onto y hy)
      N.rowSmooth raw right).1
  have ray : ∀ t ∈ Icc (0:ℝ) 1, z+t • (x-z) ∈ Ω :=
    fun _ ht => convex.add_smul_sub_mem hz hx ht
  obtain ⟨len,cancel,segment,column⟩ := hist N eq c sub basis balance imm T probe cols p hd eq₀ mem
    ⟨_,hmark,rfl⟩ ⟨_,hmark,rfl⟩ (frame _ hmark).1 ib x Ω original ray d b b1 proj diff
    scale sn lower fj
  have vb : (v:ℝ) ≤ b := fast.trans
    ((show (d:ℝ)^2 ≤ (d:ℝ) by rw [sq]; exact mul_le_of_le_one_left d.property.le (db.trans b1)).trans db)
  have small := freshRadial_close_projection N Ω original convex diff z hz
    (fun y hy => (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)).trans
      ((mul_comm _ _).trans_le ((le_div_iff₀ (by positivity : 0 < 1+P)).mp (tiny y hy))))
  obtain ⟨expansion,fee⟩ := dual N c basis v Ω Ω op (Subset.refl _) inside original z hz co inc lb small
    (freshRadial_forcing_to_slot (Nat.le_add_right J s) vb
      ((nativeKernelProjector_smooth N).mono original) proj)
    (freshRadial_forcing_to_slot (by omega : J ≤ J+s+1) vb ((graphRieszProjection_smooth N).mono original) riesz)
  have paid := pay N eq.symm c basis α nz phys imm Ω op original z x (inside hz) hx _ hmark v d b
    b1 db fast gate hgate vs (|σ| * price) (mul_nonneg (abs_nonneg _) nn)
    (fun _ => ⟨ray,len,cancel,expansion,C₀,D₀,Q,A₁,hC,hD,qn,ha,
      by
        rw [mul_assoc |σ|,mul_assoc |σ|]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg qn ha)) (abs_nonneg _),
      by
        rw [mul_assoc |σ|]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (abs_nonneg _),
      segment,column, fun t => ⟨fun a => freshRadial_at_slot hx ((fee t).1 a),
        freshRadial_at_slot hx (fee t).2⟩⟩) im u w
  apply paid.increase
  dsimp only
  exact le_of_eq (by ring)

#print axioms freshRadial_same_chart
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
