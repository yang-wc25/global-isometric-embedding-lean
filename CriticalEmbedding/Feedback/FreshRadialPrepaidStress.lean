import CriticalEmbedding.Feedback.FreshRadialNativeStress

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
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Qn" => CriticalEmbedding.E k
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ

/-- The metric fee is two positive products, not the maximum of the
individual inverse and direct prices. Costs varying with the graph or
the chosen pivot can be collected *after* choosing the packet. -/
theorem freshRadial_effective_price (J s L₀ «D» len : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (σ : ℝ) (W : X ≃L[ℝ] X) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ X)
    (z x : X) (v d b : Pos) (ρ C B c cut C₀ P Q A : ℝ) (im : Bool) (u w : X) (number : ℕ) :
    cutSiteMetricFee J s L₀ «D» len j σ W H ξ z x v d b ρ C B c cut C₀ P Q A im u w number =
    cutSiteMetricFee J s L₀ «D» len j 1 W H ξ z x v d b ρ C B c cut
      1 (|σ| * C₀*P*A) (|σ| * Q*A) 1 im u w number := by
  unfold cutSiteMetricFee physicalPrimaryStressPrice whitenedCutStressPrice physicalAnnulusPrice
  dsimp only
  simp only [abs_mul,abs_one]
  ring

/-- Prepay at one chart-space identification, not at one graph, row basis,
installation or chosen history. The symbol/damping compactness is the
ordinary shifted-template input. Only the two weighted rates are capped. -/
theorem freshRadial_uniform_price (J s L₀ : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (g C B c cut P₀ Q₀ V wCap : ℝ) (hg : 0 < g) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hc : 0 < c) (hcut : 0 ≤ cut) (hP₀ : 0 ≤ P₀) (hQ₀ : 0 ≤ Q₀)
    (hV : 1 ≤ V) (number : ℕ) :
    ∃ U > (0:ℝ), ∀ (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose = H)
      (hp : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ X),
      (∀ y : X, g*‖y‖^2 ≤ primaryDamping H y) →
      let W := physicalCoframe H hs hp
      let H' := whitenedHessian H
      let ξ' := ξ.comp W.symm.toContinuousLinearMap
      1+‖ξ'‖+2*‖primaryHessian H'‖ ≤ V → ‖W.toContinuousLinearMap‖ ≤ wCap →
      ∀ z x : X, ∀ v d b : Pos, (d:ℝ) ≤ 1 → (v:ℝ) ≤ (d:ℝ)^2 →
      ∀ ρ ∈ Icc (0:ℝ) 1, ∀ σ C₀ P Q A budget : ℝ, 0 ≤ C₀ → 0 ≤ P → 0 ≤ Q → 0 ≤ A → 0 ≤ budget →
      |σ| * C₀*P*A ≤ budget*P₀ → |σ| * Q*A ≤ budget*Q₀ →
      ∀ im : Bool, ∀ u w : X,
      cutSiteMetricFee J s L₀ (3*s+1) (s+1) j σ W H' ξ' z x v d b ρ C B c cut C₀ P Q A im u w number ≤
        budget * (U*‖j.symm (symmetricSquareProduct X u w)‖*
          ((d:ℝ)^3*(((d:ℝ)/(b:ℝ))^s+ρ^(L₀+1)))*Real.exp (-(min (g/2) c)*‖siteOffset d x z‖^2)) := by
  obtain ⟨U,pos,buy⟩ := exists_uniform_cutSiteMetricFee_gaussian J s L₀ j 1 g C B c cut
    1 P₀ Q₀ 1 V wCap hg hC hB hc hcut zero_le_one hP₀ hQ₀ zero_le_one hV number
  refine ⟨U,pos,?_⟩
  intro H hs hp ξ damp W H' ξ' value back z x v d b hd fast ρ hρ σ C₀ P Q A budget
    c₀ cp cq ca cb dual projection im u w
  rw [freshRadial_effective_price]
  refine (cutSiteMetricFee_mono J s L₀ (3*s+1) (s+1) j 1 W H' ξ' z x v d b ρ C B c cut
    hρ.1 hC hB hcut zero_le_one (by positivity) (by positivity) zero_le_one
    le_rfl dual projection le_rfl im u w number).trans ?_
  have fixed := buy H hs hp ξ damp value back z x v d b hd fast ρ hρ im u w
  refine le_trans ?_ (mul_le_mul_of_nonneg_left fixed cb)
  unfold cutSiteMetricFee
  dsimp only
  exact le_of_eq (by ring)

private theorem freshJetOnWindow {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {J : ℕ} {v : Pos} {x : CriticalEmbedding.E n} {U : Set (CriticalEmbedding.E n)} {f : CriticalEmbedding.E n → T} {B : ℝ}
    (jet : ForcingJet J v univ {x} f B) : ForcingJet J v U {x} f B :=
  ⟨jet.smooth.mono (subset_univ _),jet.budget.1.mono (subset_univ _),jet.budget.2⟩

private theorem freshBasisJetPrice {κ : Type*} [Fintype κ] {J : ℕ} {v : Pos} {x : CriticalEmbedding.E n}
    {U : Set (CriticalEmbedding.E n)} {f : CriticalEmbedding.E n → ℝ} {a price : ℝ}
    (jet : ForcingJet J v U {x} f (a * (∑ _i : κ, price))) :
    ForcingJet J v U {x} f (a * (Fintype.card κ : ℝ) * price) := by
  rw [mul_assoc a]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using jet

private theorem freshProjectionJet {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    («D» : NormalMeanChart S k F e σ) {J : ℕ} {v : Pos} {x : CriticalEmbedding.E n} {U : Set (CriticalEmbedding.E n)}
    (op : IsOpen U) (inside : U ⊆ «D».domain) (hx : x ∈ U)
    (regular : ∀ y∈«D».domain, ContDiffAt ℝ ∞ (F ∘ (e.symm : CriticalEmbedding.E n → M)) y)
    (t : S) {B : ℝ} (jet : ForcingJet J v U {x} (fun y => graphRieszProjection «D» y t) B) :
    let row := physicalMaterialShapeRow «D».stress σ (F ∘ (e.symm : CriticalEmbedding.E n → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k))
    let right := fun y => metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (row y)
    ForcingJet J v U {x} (fun y => t - right y (row y t)) B := by
  intro row right
  apply ForcingJet.congr op (singleton_subset_iff.mpr hx) jet
  intro y hy
  have shape : «D».row y = row y :=
    normalChart_physical_shape «D» y (inside hy) (regular y (inside hy))
  change t - right y (row y t) =
    t - metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv («D».row y) («D».row y t)
  rw [shape]
  <;> rfl

open Metric
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Prepay on the compact material menu before the immersion, graph,
basis, exact width and history. The only later numerical caps involve
the two products from the actual projection and the actual dual frame.
No statewise supremum over independently selected prices is needed. -/
theorem freshRadial_prepaid_stress (κ : Type*) [Fintype κ] [DecidableEq κ]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (Ω K : Set P) (ki : K ⊆ Ω) (ck : IsCompact K)
    (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ X)
    (sh : ∀ i j, ContDiffOn ℝ ∞ (fun p => H p i j) Ω) (sξ : ContinuousOn ξ Ω)
    (sym : ∀ p ∈ Ω, (H p).transpose = H p)
    (pos : ∀ p ∈ Ω, (phaseImaginaryWeight (H p)).PosDef)
    (χ : X → ℝ) (cχ : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ)
    (oneχ : ∀ y, ‖y‖ < 1 → χ y = 1) (J s L₀ : ℕ) :
    ∃ rate > (0:ℝ), ∃ price > (0:ℝ),
    ∀ {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ} (N : NormalMeanChart S k F e σ),
      j = N.stress → ∀ {o : X} (c : KernelAtlasChart N.row (N.row o).ker o)
      (basis : Module.Basis κ ℝ (N.row o).ker) (α : ℝ), σ ≠ 0 →
    let G := F ∘ (e.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ Qn
    PhysicalShapeRowSource σ α G N.frame str N.domain →
    (∀ x ∈ N.domain, Function.Injective (fderiv ℝ G x)) →
    ∀ (U : Set X), IsOpen U → U ⊆ N.domain →
    ∀ (z x : X), z ∈ c.domain → x ∈ U → ∀ (p : P) (hp : p ∈ K) (v d b : Pos),
      (b:ℝ) ≤ 1 → (d:ℝ) ≤ b → (v:ℝ) ≤ (d:ℝ)^2 →
    ∀ ρ ∈ Icc (0:ℝ) 1, ∀ (vs : List Col) (budget : ℝ), 0 ≤ budget →
    let W := physicalCoframe (H p) (sym p (ki hp)) (pos p (ki hp))
    let H' := whitenedHessian (H p)
    let rows := nativeGraphRows N c basis z
    let ops := (physicalStressArrays N.stress G rows (ξ p)).inCoframe W (nativeRoot (H p))
    let obs := primaryNormalized 1 (W z) d (W x)
    (ρ • primaryOffset z d x ∈ tsupport χ →
      (∀ τ ∈ Icc (0:ℝ) 1, z + τ • (x-z) ∈ U) ∧ vs.length = s+1 ∧
      CoefficientsVanish (ops.operators 1 H' (W z)) vs ∧
      (∀ y ∈ U, ∀ t : S, graphRieszProjection N y t =
        ∑ a, kernelGraphDual N c basis a z y t • rows y a) ∧
      ∃ C₀ D₀ Q A : ℝ, 0 ≤ C₀ ∧ 0 ≤ D₀ ∧ 0 ≤ Q ∧ 0 ≤ A ∧
        |σ| * C₀*D₀*A ≤ budget ∧ |σ| * Q*A ≤ budget ∧
        ops.Segment J s 1 (W z) obs d b C₀ ∧
        PrimaryColumnJets J 1 H' obs b vs (A*(1+‖obs‖)^(3*s+1)) ∧
        ∀ t : S, (∀ a, ForcingJet J v U {x}
          (fun y => kernelGraphDual N c basis a z y t) (‖t‖ * D₀)) ∧
          ForcingJet J v U {x} (fun y => graphRieszProjection N y t) (‖t‖ * Q)) →
    ∀ (im : Bool) (u w : X),
    let C := physicalCutChannel χ (H p) (sym p (ki hp)) (pos p (ki hp)) (ξ p) z d ρ vs im
    let R := reconstructedPosition N.stress σ G C N.frame str
    ForcingJet J v U {x} (primaryMetricVariation G R u w)
      (budget * (price * ‖N.stress.symm (symmetricSquareProduct X u w)‖ *
        ((d:ℝ)^3 * (((d:ℝ)/(b:ℝ))^s+ρ^(L₀+1))) * Real.exp (-rate*‖siteOffset d x z‖^2))) := by
  obtain ⟨_,_,V,hV,_,fore,g,hg,material⟩ :=
    native_compact_coframe_prices Ω K ki ck H ξ sh sξ sym pos
  obtain ⟨C,hC,array⟩ := exists_primary_array_price n J κ
  obtain ⟨c₀,hc,B,hB,cut,hcut,tail⟩ := exists_whitened_cut_stress K ck H ξ
    (fun i k => (sh i k).continuousOn.mono ki) (sξ.mono ki) (fun p hp => sym p (ki hp))
    (fun p hp => pos p (ki hp)) j χ cχ sχ oneχ J L₀ (3*s+1)
  obtain ⟨price,hPrice,upper⟩ := freshRadial_uniform_price J s L₀ j g C B c₀ cut 1 1 V fore
    hg hC.le hB.le hc hcut zero_le_one zero_le_one hV (Fintype.card κ)
  refine ⟨min (g/2) c₀,lt_min (half_pos hg) hc,price,hPrice,?_⟩
  intro F e σ N same o c basis α nz G str phys imm U op uN z x hz hx p hp v d b b1 db fast ρ hρ
    vs budget hb W H' rows ops obs paper im u w ch R
  subst j
  have hG : ContDiffOn ℝ ∞ G N.domain := fun x hx => (phys.regular x hx).contDiffWithinAt
  have localPhys : PhysicalShapeRowSource σ α G N.frame str U :=
    ⟨phys.positive,fun x hx => phys.regular x (uN hx),fun x hx => phys.floor x (uN hx)⟩
  have normal (x : X) (hx : x∈U) (v : Qn) := N.normal x (uN hx) v
  let t := N.stress.symm (symmetricSquareProduct X u w)
  let f := pulledPrimary (H p) (sym p (ki hp)) (pos p (ki hp)) (ξ p) z d vs
  let θ := observationCut χ z d ρ
  have hd := d.property
  have hr := hρ.1
  by_cases live : ρ • primaryOffset z d x ∈ tsupport χ
  · obtain ⟨ray,len,cancel,expands,C₀,D₀,Q,A,h₀,hD,hQ,hA,dual,projection,segment,amp,coordinate⟩ :=
      paper live
    obtain ⟨_,forePaid,symbolPaid,damp⟩ := material p hp
    let F₀ := A*(1+‖obs‖)^(3*s+1)
    have hF₀ : 0 ≤ F₀ := by dsimp only [F₀]; positivity
    have physical := graph_whitened_stress_of_raw N c basis G hG imm U op uN J s C array
      (H p) (sym p (ki hp)) (pos p (ki hp)) (ξ p) z x hz hx v d b b1 db fast ray vs len C₀ F₀
      h₀ hF₀ cancel segment amp
    have coords := graph_uncut_metric_read N c basis U op uN z x hx J v α nz phys imm
      expands D₀ (fun t => (coordinate t).1) f
      (pulledPrimary_smooth (H p) (sym p (ki hp)) (pos p (ki hp)) (ξ p) z d vs) _ physical u w im
    obtain ⟨cutJet,annular⟩ := tail p hp z x v d b (db.trans b1) db fast ρ hρ vs A hA
      (fun f hf j => (amp f hf j).1)
    have geom := freshProjectionJet N op uN hx phys.regular t (coordinate t).2
    have uncut := freshBasisJetPrice (κ := κ) coords
    have cutMetric := cut_primary_metric_jet N.stress σ α nz G N.frame str θ (covectorChannel im f) U op localPhys
      (fun y hy => imm y (uN hy)) (covectorChannel_smooth im f
        (pulledPrimary_smooth (H p) (sym p (ki hp)) (pos p (ki hp)) (ξ p) z d vs)).contDiffOn
      (N.frameSmooth.mono uN) contDiffOn_const normal u w x hx v J _ _ _ _
      (freshJetOnWindow cutJet) uncut (freshJetOnWindow (annular im)) geom
    have exactFee : ForcingJet J v U {x} (primaryMetricVariation G R u w)
        (cutSiteMetricFee J s L₀ (3*s+1) (s+1) N.stress σ W H' ((ξ p).comp W.symm.toContinuousLinearMap)
          z x v d b ρ C B c₀ cut C₀ D₀ Q A im u w (Fintype.card κ)) := by
      rw [len] at cutMetric
      exact cutMetric
    exact exactFee.increase (upper (H p) (sym p (ki hp)) (pos p (ki hp)) (ξ p) damp symbolPaid forePaid
      z x v d b (db.trans b1) fast ρ hρ σ C₀ D₀ Q A budget h₀ hD hQ hA hb
      (by simpa only [mul_one] using dual) (by simpa only [mul_one] using projection) im u w)
  · have raw := inactive_cut_metric_jet N.stress σ α nz G N.frame str U op localPhys
      (fun y hy => imm y (uN hy)) (N.frameSmooth.mono uN) contDiffOn_const normal χ sχ (H p)
      (sym p (ki hp)) (pos p (ki hp)) (ξ p) z x hx v d ρ vs im u w J live
    have bw := b.property
    exact raw.increase (by positivity)

#print axioms freshRadial_prepaid_stress

#print axioms freshRadial_effective_price
#print axioms freshRadial_uniform_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
