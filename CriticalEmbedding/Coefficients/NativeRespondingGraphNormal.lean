import CriticalEmbedding.Coefficients.NativeReferenceNormalWindow

/-! Transfer the entire elected horizontal normal to the responding H2
placement by the actual polar. The resulting graph stays in the
critical target and realizes the priced error for the original metric
while preserving its separately measured height. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Function Set Manifold Topology Bundle GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
  CriticalEmbedding.Reference Installation Installation.FiniteInstallationFamily
open scoped ContDiff Topology InnerProductSpace Classical

private theorem graphDebitTensor {base reserve horizontal vertical total : ℝ}
    (bal : reserve = base - vertical) (decomp : total = horizontal + vertical) :
    base - total = reserve - horizontal := by
  linarith only [bal, decomp]

private theorem graphDebitOrder {base metric debit bound total : ℝ}
    (balance : total = base - metric)
    (h : 0 < base - debit - metric ∧ base - debit - metric < bound) :
    0 < total - debit ∧ total - debit < bound := by
  have equal : total - debit = base - debit - metric := by linarith only [balance]
  exact equal.symm ▸ h

private theorem graphDebitCap {K A : ℝ} (hK : 0 ≤ 2*K) (ha : 0 < A)
    (h : A < min 1 (1/(2*K+1))) : (2*K)*A^2 < 1 := by
  have small : A < 1 := h.trans_le (min_le_left _ _)
  have ratio : A < 1/(2*K+1) := h.trans_le (min_le_right _ _)
  have den : 0 < 2*K+1 := add_pos_of_nonneg_of_pos hK zero_lt_one
  have square : A^2 ≤ A := by
    simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left small.le ha.le
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left square hK)
  have atOne := (lt_div_iff₀ den).mp ratio
  linarith only [atOne,ha]

private theorem graphDebitPrice {K base reserve cost : ℝ} (A : ℝ) (hK : 0 ≤ K)
    (half : (1/2 : ℝ)*base ≤ reserve) (h : cost ≤ K*A^2*base) :
    cost ≤ (2*K)*A^2*reserve := by
  calc
    _ ≤ K*A^2*base := h
    _ ≤ K*A^2*(2*reserve) := mul_le_mul_of_nonneg_left (by linarith only [half])
      (mul_nonneg hK (sq_nonneg A))
    _ = _ := by ring

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {pos : 0<n}
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Amb" => ReferenceAmbient n
local notation "Q" => ((n-2)*(n-1)/2)
local notation:max "Nrm" F:arg x:arg => normalSpace (I := IM) F x

section Transport
variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) (P u : M → ReferenceAmbient n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
  (s : ℝ) (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (inj : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x)) (door : ProjectionDoor (n := n) P u)
  (h₇ : 7≤n)
local notation "Paid" => CriticalEmbedding.E («D».beforePulse+1)
local notation "graph₀" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)

/-- The same-reference polar already present in the installed graph
split has an explicit inverse. Conjugating by it makes the second
summand exactly the polar from the elected reference to the H2 map. -/
private def respondingHorizontalChange (x : M) : Nrm P x ≃ₗᵢ[ℝ] Nrm u x :=
  (actualNormalPolarEquiv (Nrm u x) (Nrm P x) (door x)).trans
    (actualNormalPolarEquiv (Nrm u x) (Nrm u x) (same_horizontal_door (n := n) u x)).symm

private theorem horizontalChange_read (x : M) (w : Nrm P x) :
    horizontalPolarReader (n := n) (d := 2*n-1) u u (same_horizontal_door (n := n) u) x (respondingHorizontalChange P u door x w)=
      horizontalPolarReader (n := n) (d := 2*n-1) P u door x w := by
  let J := actualNormalPolarEquiv (Nrm u x) (Nrm u x) (same_horizontal_door (n := n) u x)
  let B := actualNormalPolarEquiv (Nrm u x) (Nrm P x) (door x)
  exact J.apply_symm_apply (B w)

def respondingGraphSplit (x : M) : WithLp 2 (Paid × Nrm P x) ≃ₗᵢ[ℝ] Nrm graph₀ x :=
  (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ Paid)
    (respondingHorizontalChange P u door x)).trans
    (criticalNormalSplit «D» u height s smooth hh inj h₇ x)

theorem respondingGraphSplit_read (x : M) (z : Paid) (w : Nrm P x) :
    ((respondingGraphSplit «D» P u height s smooth hh inj door h₇ x (WithLp.toLp 2 (z,w)) : Nrm graph₀ x) :
      CriticalEmbedding.E (criticalDim n)) = inventoryGraphCoordinates «D» h₇
        (graphVerticalReader (actualGraphSlope (n := n) (d := 2*n-1) (m := «D».beforePulse) u (inventoryHeight «D» height) s inj x) z +
          graphHorizontalReader («D».beforePulse+1) (horizontalPolarReader (n := n) (d := 2*n-1) P u door x) w) := by
  have read := criticalNormalSplit_read (n := n) (M := M) (pos := pos)
    «D» u height s smooth hh inj h₇ x z (respondingHorizontalChange P u door x w)
  exact read.trans (congrArg (fun v : Nrm u x =>
    inventoryGraphCoordinates «D» h₇
      (graphVerticalReader (actualGraphSlope (n := n) (d := 2*n-1) (m := «D».beforePulse)
        u (inventoryHeight «D» height) s inj x) z +
       Reference.graphLeft (2*n-1) («D».beforePulse+1) (v : Amb)))
    (horizontalChange_read (n := n) (M := M) P u door x w))
end Transport

section Debit
variable (g₀ g : Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height) (spos : 0<s) (binj : Injective height)
  (exactReserve : ∀ x v w,g₀.inner x v w = g.inner x v w-s^2*inducedMetric (I := 𝓘(ℝ,CriticalEmbedding.E n)) height x v w)
  (dist : M → M → ℝ) (cb db : ℝ) (heightFloor : Draft.heightMargins (fun x => s • height x) dist cb db)

include hh exactReserve in
private theorem graph_original_tensor (u : M → Amb) (hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u)
    (x : M) (v w : TangentSpace IM x) :
    let F := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
    g.inner x v w-inducedMetric (I := IM) F x v w =
      g₀.inner x v w-inducedMetric (I := IM) u x v w := by
  intro F
  have sm := contMDiff_referenceGraph hu hh s
  have moved := inducedMetric_linear_isometry (x := x)
    (criticalGraphCoordinates n h₇).toLinearIsometry (sm.mdifferentiableAt (by simp)) v w
  have decomp := inducedMetric_referenceGraph (x := x) (hu.mdifferentiableAt (by simp))
    (hh.mdifferentiableAt (by simp)) s v w
  exact graphDebitTensor (exactReserve x v w) (moved.trans decomp)

/-- For a responding horizontal map, assemble the actual critical graph
in the same height block for which the reserve was paid. -/
def RespondingGraph (f P : M → Amb) (H : ℝ → Phase1.CovariantTwoTensorField n M) (A η price : ℝ) : Prop :=
  ∃ u : M → Amb, ∃ hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u,
    ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x), ∃ door : ProjectionDoor (n := n) P u,
    let F := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
    (∀ x,‖u x-f x‖≤price*A) ∧ referenceDerivativeBound g₀ f u (price*A) ∧
    (∀ x,‖(Nrm u x).starProjection-(Nrm P x).starProjection‖≤1/2) ∧
    ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F ∧ IsClosedEmbedding F ∧
    (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) F x)) ∧
    Draft.heightMargins (criticalHeightReadout n h₇ ∘ F) dist cb db ∧ Draft.heightMargins F dist cb db ∧
    (∀ x v w,g.inner x v w-inducedMetric (I := IM) F x v w=g₀.inner x v w-inducedMetric (I := IM) u x v w) ∧
    (∀ x (v : TangentSpace IM x),v≠0 →
      let error := g.inner x v v-inducedMetric (I := IM) F x v v-H A x v v
      0<error ∧ error<η*g₀.inner x v v) ∧
    ∀ {pos : 0<n} («D» : NativeInventory IM M n pos) (x : M),
      ∃ e : WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm P x) ≃ₗᵢ[ℝ] Nrm F x,
      ∀ z w,(e (WithLp.toLp 2 (z,w))).val = inventoryGraphCoordinates «D» h₇
        (graphVerticalReader (actualGraphSlope (n := n) (d := 2*n-1) (m := «D».beforePulse) u (inventoryHeight «D» height) s inj x) z +
          graphHorizontalReader («D».beforePulse+1) (horizontalPolarReader (n := n) (d := 2*n-1) P u door x) w)

include hh spos binj exactReserve heightFloor in
theorem responding_graphs_for_debits (f P : M → Amb) (buy : HandlesHorizontalDebits g₀ f P)
    (K : ℝ) (nonneg : 0≤K) :
    ∃ A₀ C : ℝ,0<A₀ ∧ 0<C ∧
      ∀ H : ℝ → Phase1.CovariantTwoTensorField n M,∀ A : ℝ,0<A → A<A₀ → K*A^2<1 →
        Phase1.IsSmoothSymmetricTensor (H A) → (∀ x v,|H A x v v| ≤ K*A^2*g₀.inner x v v) →
        ∀ η : ℝ,0<η → RespondingGraph g₀ g h₇ height s dist cb db f P H A η C := by
  obtain ⟨A₀,C,pos,cpos,respond⟩ := buy K nonneg
  refine ⟨A₀,C,pos,cpos,?_⟩
  intro H A hA lA scaled smoothH priceH η hη
  obtain ⟨u,hu,inj,err,hpos,first,pgap,door⟩ := respond H A hA lA scaled smoothH priceH η hη
  let G := referenceGraph u height s
  let J := criticalGraphCoordinates n h₇
  let F := J ∘ G
  have smoothG := contMDiff_referenceGraph hu hh s
  have closedG := isClosedEmbedding_referenceGraph hu hh binj spos.ne'
  have smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F :=
    J.toLinearIsometry.toContinuousLinearMap.contMDiff.comp smoothG
  have readout : criticalHeightReadout n h₇ ∘ F = (fun x => s • height x) :=
    funext (criticalHeightReadout_graph h₇ u height s)
  have margin : Draft.heightMargins (criticalHeightReadout n h₇ ∘ F) dist cb db :=
    (congrArg (fun H : M → CriticalEmbedding.E Q => Draft.heightMargins H dist cb db) readout).mpr heightFloor
  have tensor := graph_original_tensor g₀ g h₇ height s hh exactReserve u hu
  refine ⟨u,hu,inj,door,hpos,first,pgap,smooth,smooth.continuous.isClosedEmbedding
    (J.injective.comp closedG.injective),?_,margin,heightMargins_of_linear_projection (F := F)
    (criticalHeightReadout n h₇) (criticalHeightReadout_norm_le n h₇) margin,tensor,?_,?_⟩
  · intro x
    exact injective_mfderiv_linear_isometry J.toLinearIsometry (smoothG.mdifferentiableAt (by simp))
      (injective_mfderiv_referenceGraph (hu.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp)) (inj x) s)
  · intro x v hv
    exact graphDebitOrder (tensor x v v) (err x v hv)
  · intro _ «D» x
    exact ⟨respondingGraphSplit «D» P u height s hu hh inj door h₇ x,
      respondingGraphSplit_read «D» P u height s hu hh inj door h₇ x⟩

end Debit


/-- A price measured in the original metric can be used directly. The
absolute amplitude threshold absorbs both the conversion to the
reserved metric and the strict positivity required in H2. -/
def OriginalMetricGraphResponse (g₀ g : Draft.Metric n M) (h₇ : 7≤n)
    (height : M → CriticalEmbedding.E Q) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (f P : M → Amb) : Prop :=
  ∀ K : ℝ,0≤K → ∃ A₀ C : ℝ,0<A₀ ∧ 0<C ∧
    ∀ H : ℝ → Phase1.CovariantTwoTensorField n M,∀ A : ℝ,0<A → A<A₀ →
      Phase1.IsSmoothSymmetricTensor (H A) → (∀ x v,|H A x v v| ≤ K*A^2*g.inner x v v) →
      ∀ η : ℝ,0<η → RespondingGraph g₀ g h₇ height s dist cb db f P H A η C

theorem original_metric_graph_response (g₀ g : Draft.Metric n M) (h₇ : 7≤n)
    (height : M → CriticalEmbedding.E Q) (s : ℝ)
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height) (spos : 0<s) (binj : Injective height)
    (reserve : ∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I := IM) height x v w)
    (half : ∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v)
    (dist : M → M → ℝ) (cb db : ℝ) (margin : Draft.heightMargins (fun x => s • height x) dist cb db)
    (f P : M → Amb) (buy : HandlesHorizontalDebits g₀ f P) : OriginalMetricGraphResponse g₀ g h₇ height s dist cb db f P := by
  intro K hK
  have hK₂ : 0≤2*K := by positivity
  obtain ⟨a,C,ha,hC,resp⟩ := responding_graphs_for_debits g₀ g h₇ height s hh spos binj reserve
    dist cb db margin f P buy (2*K) hK₂
  let cap := 1/(2*K+1)
  have denom : 0<2*K+1 := add_pos_of_nonneg_of_pos hK₂ zero_lt_one
  have hc : 0<cap := one_div_pos.mpr denom
  refine ⟨min a (min 1 cap),C,lt_min ha (lt_min zero_lt_one hc),hC,?_⟩
  intro H A hA upper smooth price η hη
  have scaled := graphDebitCap hK₂ hA (upper.trans_le (min_le_right a (min 1 cap)))
  refine resp H A hA (upper.trans_le (min_le_left _ _)) scaled smooth ?_ η hη
  exact fun x v => graphDebitPrice A hK (half x v) (price x v)

section ReservedHeight
attribute [local instance 2000] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm

/-- Choose the separating height before the horizontal bundle. Every purchase
on that bundle gives a response for the same original metric and margins. -/
private theorem reserved_height_graph_response (h₇ : 7≤n) (g : Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I := IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ∀ f P : M → Amb, HandlesHorizontalDebits g₀ f P →
          OriginalMetricGraphResponse g₀ g h₇ height s dist cb db f P := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let dist := fun x y : M => (riemannianEDist IM x y).toReal
  obtain ⟨b₀,smooth,embed,injd⟩ := heightExists_of_compact (n := n) (M := M)
  let J := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1
  let height := J ∘ b₀
  have sm : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height := J.toContinuousLinearMap.contMDiff.comp smooth
  have hinj : Injective height := J.injective.comp embed.injective
  obtain ⟨s,hs,g₀,reserve,half⟩ := exists_reserved_height_metric g height sm
  obtain ⟨cb,db,hm⟩ := exists_scaled_vertical_heightMargins h₇ g b₀
    (smooth.of_le (by simp)) embed.injective injd hs
  have readHeight : (fun x => s • height x) = (fun x => J (s • b₀ x)) :=
    funext fun x => (map_smul J s (b₀ x)).symm
  have margin : Draft.heightMargins (fun x => s • height x) dist cb db :=
    (congrArg (fun H : M → CriticalEmbedding.E Q => Draft.heightMargins H dist cb db) readHeight).mpr hm
  refine ⟨b₀,smooth,embed,s,hs,g₀,cb,db,reserve,half,margin,?_⟩
  intro f P buy
  exact original_metric_graph_response g₀ g h₇ height s sm hs hinj
    reserve half dist cb db margin f P buy

/-- The separating height is chosen once. After the R03 horizontal
limit and its approximation estimates have been constructed for the
resulting reserved metric, a single smooth normal bundle supports the
elected coefficients and every subsequent debited critical graph. -/
theorem height_and_responding_four_directions (hn : originalFourThreshold≤n) (g : Draft.Metric n M)
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans ((le_max_right _ _).trans hn)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I := IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
          ∃ (P : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ P ∧
          ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x),
            (∀ x,‖P x-f x‖≤a) ∧ referenceDerivativeBound g₀ f P a ∧
            FourDirectionPulseData P inj g U Nmin ∧ OriginalMetricGraphResponse g₀ g h₇ height s dist cb db f P := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,smooth,embed,s,hs,g₀,cb,db,reserve,half,margin,respond⟩ :=
    reserved_height_graph_response h₇ g
  refine ⟨b₀,smooth,embed,s,hs,g₀,cb,db,reserve,half,margin,?_⟩
  intro f hf contract
  obtain ⟨P,a,pa,upper,sP,inj,pos,der,fields,buy⟩ :=
    four_directions_on_smooth_horizontal_reference hn g₀ g f hf contract U hU Nmin
  exact ⟨P,a,pa,upper,sP,inj,pos,der,fields,respond f P buy⟩

end ReservedHeight

#print axioms graph_original_tensor
#print axioms respondingHorizontalChange
#print axioms horizontalChange_read
#print axioms graphDebitTensor
#print axioms graphDebitOrder
#print axioms graphDebitCap
#print axioms graphDebitPrice
#print axioms height_and_responding_four_directions
#print axioms respondingGraphSplit_read
#print axioms responding_graphs_for_debits
#print axioms respondingGraphSplit
#print axioms RespondingGraph
#print axioms OriginalMetricGraphResponse
#print axioms original_metric_graph_response
#print axioms reserved_height_graph_response

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
