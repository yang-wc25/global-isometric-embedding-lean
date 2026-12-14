import CriticalEmbedding.Coefficients.NativeReferenceHeightReserve
import CriticalEmbedding.Coefficients.NativeReservedGraphResponse

/-! Choose the separating height and a smooth horizontal reference
before any neighbourhood, frequency or graph debit is specified. -/

noncomputable section
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology Bundle Manifold InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference Installation Installation.FiniteInstallationFamily Stress

attribute [local instance 2100] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Amb" => ReferenceAmbient n

private theorem projection_fee_positive {ξ : ℝ} (hξ : 0<ξ) :
    0 < min (1/16 : ℝ) (ξ/8) := lt_min (by norm_num) (div_pos hξ (by norm_num))

private theorem projection_fee_cap {A₀ C ξ : ℝ} (hC : 0<C) :
    C * min A₀ (min (1/16) (ξ/8)/C) ≤ min (1/16) (ξ/8) := by
  rw [mul_comm]
  exact (le_div_iff₀ hC).mp (min_le_right _ _)

private theorem projection_fee_small {a b ξ : ℝ}
    (ha : a < min (1/16) (ξ/8)) (hb : b < min (1/16) (ξ/8)) :
    4*(a+b)<ξ := by
  have ha' : a < ξ/8 := ha.trans_le (min_le_right _ _)
  have hb' : b < ξ/8 := hb.trans_le (min_le_right _ _)
  linarith only [ha',hb']

private theorem reference_half_bound {a ξ : ℝ} (ha : a < min (1/16) (ξ/8)) : a ≤ 1/2 :=
  (ha.le.trans (min_le_left _ _)).trans (by norm_num)

/-- Use the zero debit to choose a smooth immersion at a prescribed
accuracy. Its position and its derivative use a single price. -/
theorem smooth_normal_reference_at_tolerance (g : Draft.Metric n M)
    (f : M → Amb) (hf : Draft.c1Realizes g f) (contract : Draft.approximationContract g f)
    (ξ : ℝ) (hξ : 0<ξ) :
    ∃ (P : M → Amb) (a : ℝ),0<a ∧ a<min (1/16) (ξ/8) ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ P ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x)) ∧
      (∀ x,‖P x-f x‖≤a) ∧ referenceDerivativeBound g f P a := by
  obtain ⟨A₀,C,hA₀,hC,buy⟩ := contract 0 le_rfl
  obtain ⟨A,hA,low⟩ := exists_between (lt_min hA₀ (div_pos (projection_fee_positive hξ) hC))
  have fee := (mul_lt_mul_of_pos_left low hC).trans_le
    (projection_fee_cap (A₀:=A₀) (ξ:=ξ) hC)
  obtain ⟨P,smooth,inj,_,d0,d1⟩ := buy A hA (low.trans_le (min_le_left _ _))
    g (fun _ _ => by simp) 1 zero_lt_one
  refine ⟨P,C*A,mul_pos hC hA,fee,smooth,inj,d0,?_⟩
  intro x v
  have h := d1 x v
  change inner ℝ (mvfderiv IM (P-f) x v) (mvfderiv IM (P-f) x v)≤_ at h
  simpa only [mvfderiv_sub ((smooth x).mdifferentiableAt (by simp))
    ((hf.1 x).mdifferentiableAt (by simp)),sub_apply,real_inner_self_eq_norm_sq] using h

/-- Fix the smooth normal at tolerance ξ before the price of a tensor
family is supplied. Each nonnegative price K, including zero, gives a
positive graph price and one amplitude cap before the tensor and final
accuracy are specified. The projection estimate concerns the same
horizontal placement as the graph, its readout and its metric error. -/
theorem reserved_graph_at_projection_tolerance (g₀ g : Draft.Metric n M) (h₇ : 7≤n)
    (height : M → CriticalEmbedding.E Q) (s : ℝ)
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height) (hs : 0<s) (inject : Injective height)
    (reserved : ∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w)
    (half : ∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v)
    (dist : M → M → ℝ) (cb db : ℝ) (margins : Draft.heightMargins (fun x => s • height x) dist cb db)
    (ξ : ℝ) (hξ : 0<ξ) (f : M → Amb) (exactGram : Draft.c1Realizes g₀ f)
    (approximation : Draft.approximationContract g₀ f) :
    ∃ (P : M → Amb) (a : ℝ),0<a ∧ a<min (1/16) (ξ/8) ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ P ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x)) ∧
      (∀ x,‖P x-f x‖≤a) ∧ referenceDerivativeBound g₀ f P a ∧
      ∀ K : ℝ,0≤K → ∃ A₀ C : ℝ,0<A₀ ∧ 0<C ∧ C*A₀≤min (1/16) (ξ/8) ∧
        ∀ H : ℝ → Phase1.CovariantTwoTensorField n M,∀ A : ℝ,0<A → A<A₀ →
          Phase1.IsSmoothSymmetricTensor (H A) → (∀ x v,|H A x v v|≤K*A^2*g.inner x v v) →
          ∀ η : ℝ,0<η → ∃ u : M → Amb,OriginalGraphAt g₀ g h₇ height s dist cb db f P (H A) A C η u ∧
            4*(a+C*A)<ξ ∧ ∀ x,‖(normalSpace (I:=IM) u x).starProjection -
              (normalSpace (I:=IM) P x).starProjection‖≤4*(a+C*A) := by
  obtain ⟨P,a,ha,small,smooth,imm,close,der⟩ :=
    smooth_normal_reference_at_tolerance g₀ f exactGram approximation ξ hξ
  have buy := handles_horizontal_debits g₀ f P exactGram approximation a ha.le
    (small.le.trans (min_le_left _ _)) der
  have response := original_metric_graph_response g₀ g h₇ height s hh hs inject reserved half
    dist cb db margins f P buy
  refine ⟨P,a,ha,small,smooth,imm,close,der,?_⟩
  intro K hK
  obtain ⟨A₀,C,hA₀,hC,serve⟩ := response K hK
  have fee := projection_fee_cap (A₀:=A₀) (ξ:=ξ) hC
  refine ⟨min A₀ (min (1/16) (ξ/8)/C),C,lt_min hA₀ (div_pos (projection_fee_positive hξ) hC),
    hC,fee,?_⟩
  intro H A hA low smoothH priceH η hη
  have upper := (mul_lt_mul_of_pos_left low hC).trans_le fee
  obtain ⟨u,placed⟩ := RespondingGraph.placement
    (serve H A hA (low.trans_le (min_le_left _ _)) smoothH priceH η hη)
  refine ⟨u,placed,projection_fee_small small upper,?_⟩
  exact reference_projection_estimate g₀ f P u exactGram a (C*A) ha.le (mul_pos hC hA).le
    (reference_half_bound small) (reference_half_bound upper) der placed.derivative

/-- Every C¹ realization of the reserved metric has a single smooth
normal reference with both first order estimates. The graph prices for
this reference are uniform in the tensor family and final accuracy. -/
theorem original_metric_reserved_horizontal_response (h₇ : 7≤n) (g : Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
          ∃ (refF : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ refF ∧
          ∃ imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) refF x),
            (∀ x,‖refF x-f x‖≤a) ∧ referenceDerivativeBound g₀ f refF a ∧
            OriginalMetricGraphResponse g₀ g h₇ height s dist cb db f refF := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let dist := fun x y : M => (riemannianEDist IM x y).toReal
  obtain ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
      readout,graph⟩ := original_reference_height_reserve h₇ g
  let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readout,graph,?_⟩
  let ξ := min (1/2:ℝ) (min cb db)
  have hξ : 0<ξ := lt_min (by norm_num) (lt_min margins.1 margins.2.1)
  intro f exactGram approximation
  obtain ⟨P,a,positive,small,smoothRef,immRef,close,der,respond⟩ :=
    reserved_graph_at_projection_tolerance g₀ g h₇ height s hh hs inject reserved half
      dist cb db margins ξ hξ f exactGram approximation
  refine ⟨P,a,positive,small.le.trans (min_le_left _ _),smoothRef,immRef,close,der,?_⟩
  intro K hK
  obtain ⟨A₀,C,hA₀,hC,_,buy⟩ := respond K hK
  refine ⟨A₀,C,hA₀,hC,?_⟩
  intro H A hA low smoothH priceH η hη
  obtain ⟨u,placed,short,gap⟩ := buy H A hA low smoothH priceH η hη
  have bound : 4*(a+C*A)≤1/2 := short.le.trans (min_le_left _ _)
  refine ⟨u,placed.smooth,placed.immersive,placed.door,placed.position,placed.derivative,
    fun x => (gap x).trans bound,placed.graph_smooth,placed.graph_closed,placed.graph_immersive,
    placed.height_margin,placed.graph_margin,placed.tensor,placed.error,?_⟩
  intro pos inventory x
  exact placed.split inventory x

#print axioms smooth_normal_reference_at_tolerance
#print axioms reserved_graph_at_projection_tolerance
#print axioms original_metric_reserved_horizontal_response
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
