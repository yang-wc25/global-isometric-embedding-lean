import CriticalEmbedding.Feedback.SlowPair
import CriticalEmbedding.Feedback.SlowSynthesis

/-!
# Envelopes of the two actual sampled fields

Keep both quadratures and their original chart. The homogeneous
response costs an inverse cube of the packet width when read as
a velocity. The additional normal response to the forced row costs
only an inverse square. Both are computed on the same moving row.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09 Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Paper.SymmetricSquareNorms SignedPencils.P04
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open scoped Classical BigOperators ContDiff Topology TensorProduct
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

variable {n dim : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Q" => CriticalEmbedding.E dim
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}

/-- The charged normal part of one of the two slow positions. The
minus one-half acts on the input row, before the moving inverse. -/
def nativeSampledNormalPrice (dim J : ℕ) (B I H : ℝ) : ℝ :=
  (2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*(|(-(1/2:ℝ))| * H)*registeredCompFee J (max 1 B) I))

private def sampledNormal (met : S ≃L[ℝ] StrongDual ℝ S) (shape : S →L[ℝ] Q)
    (frame : Q →L[ℝ] Y) : StrongDual ℝ S →L[ℝ] Y :=
  let read := (ContinuousLinearMap.compL ℝ Q S ℝ).flip (metricRowRightInverse met shape)
  let half := (-(1/2:ℝ)) • ContinuousLinearMap.id ℝ (StrongDual ℝ S)
  frame.comp ((registeredRiesz dim).comp (read.comp half))

private theorem sampled_vector_split
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → Q →L[ℝ] Y)
    (cut original : X → X) (T : X → StrongDual ℝ S) (z : X)
    (same : cut =ᶠ[𝓝 z] original) (shape : S →L[ℝ] Q)
    (read : shape = physicalMaterialShapeRow j μ G frame
      (fun _ => ContinuousLinearMap.id ℝ Q) z) :
    let str := fun _ : X => ContinuousLinearMap.id ℝ Q
    registeredSlotVector j met μ G frame str cut T z =
      registeredSlotVector j met μ G frame str original 0 z +
        sampledNormal met shape (frame z) (T z) := by
  intro str
  let H := homogeneousStress j G original z
  have split : metricRowCoefficient met shape (H - (1/2:ℝ) • T z) =
      metricRowCoefficient met shape H + metricRowCoefficient met shape ((-(1/2:ℝ)) • T z) := by
    apply ContinuousLinearMap.ext
    intro u
    let y := metricRowRightInverse met shape u
    change H y - (1/2:ℝ) * T z y = H y + (-(1/2:ℝ)) * T z y
    ring
  have lift := congrArg (fun p : StrongDual ℝ Q => frame z (registeredRiesz dim p)) split
  change frame z (registeredRiesz dim (metricRowCoefficient met shape (H - (1/2:ℝ) • T z))) =
    frame z (registeredRiesz dim (metricRowCoefficient met shape H +
      metricRowCoefficient met shape ((-(1/2:ℝ)) • T z))) at lift
  rw [map_add,map_add] at lift
  simp only [registeredSlotVector,str,same.eq_of_nhds,homogeneousStress_congr_germ j G same,
    ← read,Pi.zero_apply,smul_zero,sub_zero,ContinuousLinearMap.id_apply,add_assoc]
  exact congrArg (fun v => freeGramRightInverse (fderiv ℝ G z) (μ • original z) + v) lift

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

private theorem sampled_normal_field
    {F : M → Y} {e : OpenPartialHomeomorph M X} {μ : ℝ}
    (N : NormalMeanChart S dim F e μ) (met : S ≃L[ℝ] StrongDual ℝ S)
    {O window : Set X} {d : Pos} {τ B I H : ℝ} {J ord : ℕ}
    (op : IsOpen O) (dom : O ⊆ N.domain) (inside : O ⊆ window)
    (fit : (d:ℝ) ≤ 2*τ) (order : J ≤ ord)
    (rows : PurchasedNormalRowBounds N met ord window τ B I)
    (positive : ∀ p : S, p ≠ 0 → 0 < met p p)
    (T : X → StrongDual ℝ S) (paid : ForcingJet J d O O T H) :
    ForcingJet J d O O (fun z => sampledNormal met (N.row z) (N.frame z) (T z))
      (nativeSampledNormalPrice dim J B I H) :=
  registered_fine_position_normal N met op dom inside fit order rows positive
    ((-(1/2:ℝ)) • T) (ForcingJet.scale op Subset.rfl (-(1/2:ℝ)) paid)

/-- Rotate the actual fields, including their additional normal terms.
The carrier only has to agree with the solving carrier on this open set. -/
private theorem sampled_rotation
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → Q →L[ℝ] Y)
    (e : OpenPartialHomeomorph M X) (O : Set X) (op : IsOpen O)
    (c : X) (d : Pos) (β : Fin 2 → StrongDual ℝ X)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (gate : X → ℝ) (actual carrier : X → ℂ) (same : EqOn actual carrier O)
    (R I : X → StrongDual ℝ S) (U V : M → Y) (F H : X → Y)
    (shape : X → S →L[ℝ] Q) :
    let str := fun _ : X => ContinuousLinearMap.id ℝ Q
    let raw := ordinaryReturnCovectors c d β actual A B a b
    let plain := ordinaryReturnCovectors c d β carrier A B a b
    let vel := fun z => sampledNormal met (shape z) (frame z)
    let C := fun z => gate z • (plain z).1
    let Dᵢ := fun z => gate z • (plain z).2
    RegisteredSlotRepresentatives j met μ G frame str e O gate raw actual R I U V →
    (∀ z ∈ O, shape z = physicalMaterialShapeRow j μ G frame str z) →
    (∀ z ∈ O,
      registeredSlotVector j met μ G frame str C 0 z = (carrier z).re • F z + (-(carrier z).im) • H z ∧
      registeredSlotVector j met μ G frame str Dᵢ 0 z = (carrier z).im • F z + (carrier z).re • H z) →
    ∀ z ∈ O,
      U (e.symm z) = (carrier z).re • (F z+vel z (R z)) + (-(carrier z).im) • (H z+vel z (I z)) ∧
      V (e.symm z) = (carrier z).im • (F z+vel z (R z)) + (carrier z).re • (H z+vel z (I z)) := by
  intro str raw plain vel C Dᵢ reps read rotate z hz
  have germ : raw =ᶠ[𝓝 z] plain := by
    filter_upwards [op.mem_nhds hz] with w hw
    dsimp only [raw,plain,ordinaryReturnCovectors]
    rw [same hw]
  have g₁ : (fun w => gate w • (raw w).1) =ᶠ[𝓝 z] C := by
    filter_upwards [germ] with w hw
    exact congrArg (fun v : X × X => gate w • v.1) hw
  have g₂ : (fun w => gate w • (raw w).2) =ᶠ[𝓝 z] Dᵢ := by
    filter_upwards [germ] with w hw
    exact congrArg (fun v : X × X => gate w • v.2) hw
  constructor
  · refine (reps.1 hz).trans ((sampled_vector_split j met μ G frame _ C
      (fun t => (actual t).re • R t - (actual t).im • I t) z g₁
      (shape z) (read z hz)).trans ?_)
    change registeredSlotVector j met μ G frame str C 0 z +
      vel z ((actual z).re • R z - (actual z).im • I z) = _
    rw [(rotate z hz).1,same hz,map_sub,map_smul,map_smul,smul_add,smul_add,neg_smul,neg_smul]
    abel
  · refine (reps.2 hz).trans ((sampled_vector_split j met μ G frame _ Dᵢ
      (fun t => (actual t).im • R t + (actual t).re • I t) z g₂
      (shape z) (read z hz)).trans ?_)
    change registeredSlotVector j met μ G frame str Dᵢ 0 z +
      vel z ((actual z).im • R z + (actual z).re • I z) = _
    rw [(rotate z hz).2,same hz,map_add,map_smul,map_smul,smul_add,smul_add]
    abel

variable {κ L : Type*} [DecidableEq κ] [Fintype L]

/-- Charge a single actual edge, with or without a forced row. The
given profile price is undivided. Dividing by the cube of the width
here preserves that cost exactly in the slow-field estimate. -/
theorem native_sampled_slot_envelope
    {J ord grade : ℕ} {site : MixedPhysicalSite κ L n M} {o : L}
    (N : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N.domain) (tensor : N.stress = j) (metric : N.metric c = met)
    {Ω Z O window : Set X} {d mesh : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ h η solution value rowCost : ℝ}
    (geo : PhysicalSourceRowGeometry N.stress site.slope
      (site.G ∘ ((site.chart o).symm : X → M)) N.frame
      (fun _ : X => ContinuousLinearMap.id ℝ Q) Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen O) (inside : O ⊆ Ω) (target : Ω ⊆ (site.chart o).target)
    (sample : O ⊆ Z) (dom : O ⊆ N.domain) (room : O ⊆ window)
    (order : J+1+1 ≤ ord) (fits : (d:ℝ) ≤ mesh) (narrow : (d:ℝ) ≤ ℓ)
    (small : (d:ℝ) ≤ 1) (fit : ℓ ≤ 2*τ) (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N met ord window τ B₁ invoice)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X) (right : ‖β‖ ≤ Bβ) (hf : ‖ξ‖ ≤ freq)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (gate : X → ℝ) (hi : J+1 ≤ grade) (cut : ForcingJet (grade+1) mesh O O gate Cχ)
    (profiles : ∀ k ≤ grade, RegisteredProfileCosts grade k A B a b (solution*h^(-η)*value))
    (actual : X → ℂ) (same : EqOn actual (doubleVisitPhase d c ξ) O)
    (R I : X → StrongDual ℝ S) (realPart : ForcingJet (J+1) d O O R rowCost)
    (imagPart : ForcingJet (J+1) d O O I rowCost)
    (U V : M → Y) :
    let e := site.chart o
    let G := site.reference ∘ (e.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ Q
    let cost := registeredFineSlowLiftPrice j dim (J+1) cG G₀ Cχ freq Bβ B₁ invoice
    let normal := nativeSampledNormalPrice dim (J+1) B₁ invoice rowCost
    let bill := solution*h^(-η)*(value/(d:ℝ)^3)
    RegisteredSlotRepresentatives N.stress (N.metric c) site.σ G N.frame str e O gate
      (ordinaryReturnCovectors c d β actual A B a b) actual R I U V →
    SlowPair J d c ξ O (U ∘ (e.symm : X → M)) (V ∘ (e.symm : X → M))
      (cost*bill+normal/(d:ℝ)^2) := by
  intro e G str cost normal bill fields
  let carrier := doubleVisitPhase d c ξ
  let cov := ordinaryReturnCovectors c d β carrier A B a b
  let C := fun z => gate z • (cov z).1
  let Dᵢ := fun z => gate z • (cov z).2
  let read := fun cut => registeredSlotVector N.stress (N.metric c) site.σ G N.frame str cut 0
  let first := read C ∘ (e : M → X)
  let second := read Dᵢ ∘ (e : M → X)
  have plain : RegisteredSlotRepresentatives N.stress (N.metric c) site.σ G N.frame str e Ω
      gate cov carrier 0 0 first second := by
    constructor
    · intro z hz
      simp only [first,read,C,Function.comp_apply,e.right_inv (target hz),Pi.zero_apply,
        smul_zero,sub_zero] <;> rfl
    · intro z hz
      simp only [second,read,Dᵢ,Function.comp_apply,e.right_inv (target hz),Pi.zero_apply,
        smul_zero,add_zero] <;> rfl
  have scaled (k : ℕ) (hk : k ≤ grade) :
      RegisteredProfileCosts grade k A B a b (solution*h^(-η)*((d:ℝ)^3*(value/(d:ℝ)^3))) := by
    rw [mul_div_cancel₀ _ (pow_ne_zero 3 d.property.ne')]
    exact profiles k hk
  obtain ⟨F,H,leftJet,rightJet,rotate⟩ :=
    registered_fine_slow_fields (site:=site) (o:=o) (J:=J+1) (d₀:=d) (mesh:=mesh)
      (h₀:=h) (η:=η) N j met c hc tensor metric geo op inside sample dom room order fits
      narrow small fit cg hg rows β ξ right hf
      (fun _ => A) (fun _ => B) (fun _ => a) (fun _ => b) (fun _ => gate) (fun _ => grade)
      (fun _ : Fin (0+1) => solution) (fun _ => value/(d:ℝ)^3) 0 hi cut scaled first second plain
  have good : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have shape (z : X) (hz : z ∈ O) :
      N.row z = physicalMaterialShapeRow N.stress site.σ G N.frame str z := by
    apply normalChart_physical_shape N z (dom hz)
    exact ((site.smooth _).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas good (target (inside hz)))).contDiffAt
  have rotated (z : X) (hz : z ∈ O) :
      read C z = (carrier z).re • F z + (-(carrier z).im) • H z ∧
      read Dᵢ z = (carrier z).im • F z + (carrier z).re • H z := by
    have got := rotate z hz
    change first (e.symm z) = _ ∧ second (e.symm z) = _ at got
    simpa only [first,second,carrier,doubleVisitPhase,Function.comp_apply,
      e.right_inv (target (inside hz))] using got
  let extra := fun z => sampledNormal (N.metric c) (N.row z) (N.frame z)
  have atRow (T : X → StrongDual ℝ S) (paid : ForcingJet (J+1) d O O T rowCost) :
      ForcingJet (J+1) d O O (fun z => extra z (T z)) normal := by
    have actualRows : PurchasedNormalRowBounds N (N.metric c) ord window τ B₁ invoice :=
      by rw [metric]; exact rows
    exact sampled_normal_field N (N.metric c) op dom room (narrow.trans fit)
      ((Nat.le_succ (J+1)).trans order) actualRows (N.positive c hc) T paid
  have combine (P : X → Y) (T : X → StrongDual ℝ S)
      (regular : ForcingJet (J+1) d O O P (cost*(d:ℝ)^2*bill))
      (paid : ForcingJet (J+1) d O O T rowCost) :
      ForcingJet (J+1) d O O (P + fun z => extra z (T z))
        ((d:ℝ)^2*(cost*bill+normal/(d:ℝ)^2)) := by
    rw [mul_add,mul_div_cancel₀ _ (pow_ne_zero 2 d.property.ne'),
      ← mul_assoc ((d:ℝ)^2),mul_comm ((d:ℝ)^2) cost]
    exact ForcingJet.add op Subset.rfl regular (atRow T paid)
  refine ⟨_,_,combine F R leftJet realPart,combine H I rightJet imagPart,?_⟩
  exact sampled_rotation N.stress (N.metric c) site.σ G N.frame e O op c d β A B a b
    gate actual carrier same R I U V F H N.row fields shape rotated

#print axioms nativeSampledNormalPrice
#print axioms native_sampled_slot_envelope


/-- Sum over the actual edge set, which can have different numbers of
edges in different visits. Compute both entries of the recorded velocity
table using the same phase and the same fields as the physical strain. -/
theorem native_sampled_velocity
    {Edges : Type*} [Fintype Edges] {J : ℕ} {W : QuarticWeight n M}
    (tab : WeightCarrierTable W) (e : OpenPartialHomeomorph M X)
    (chart : e ∈ maximalAtlas IM ∞ M) (i : Fin W.count)
    (c : X) (d : Pos) (ξ : StrongDual ℝ X) {freq : ℝ}
    (hf : ‖ξ‖ ≤ freq) (small : (d:ℝ) ≤ 1)
    {O : Set X} (op : IsOpen O) (target : O ⊆ e.target)
    (U V : Edges → M → Y) (speed : Edges → ℝ)
    (paid : ∀ l, SlowPair J d c ξ O (U l ∘ (e.symm : X → M))
      (V l ∘ (e.symm : X → M)) (speed l))
    (first : W.realField i = ∑ l, U l) (second : W.imagField i = ∑ l, V l)
    (same : EqOn (tab.phase i) (doubleVisitPhase d c ξ) O) :
    let fee := (1+(2:ℝ)^J*(2*freq))*(∑ l, speed l)
    ForcingJet J d O O (fun x => (fullIntegerVelocityOperators tab e x (some i)).1) fee ∧
    ForcingJet J d O O (fun x => (fullIntegerVelocityOperators tab e x (some i)).2) fee := by
  intro fee
  unfold SlowPair at paid
  choose re im field using paid
  have sumJet (u : Edges → X → Y)
      (f : ∀ l, ForcingJet (J+1) d O O (u l) ((d:ℝ)^2*speed l)) :
      ForcingJet (J+1) d O O (∑ l, u l) ((d:ℝ)^2*(∑ l, speed l)) := by
    have bound := ForcingJet.sum op Subset.rfl Finset.univ u
      (fun l => (d:ℝ)^2*speed l) (fun l _ => f l)
    rw [← Finset.mul_sum] at bound
    apply ForcingJet.congr op Subset.rfl bound
    intro x _
    simp only [Finset.sum_apply] <;> rfl
  have left := sumJet re (fun l => (field l).1)
  have right := sumJet im (fun l => (field l).2.1)
  have ns : 0 ≤ ∑ l, speed l := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos d.2)
    rw [mul_zero]
    exact left.budget.2.1
  apply registered_fine_slow_table tab e chart i c d ξ hf ns small op target _ _ left right same
  intro x hx
  rw [first,second]
  simp only [Finset.sum_apply,Finset.smul_sum,← Finset.sum_add_distrib]
  exact ⟨Finset.sum_congr rfl (fun l _ => ((field l).2.2 x hx).1),
    Finset.sum_congr rfl (fun l _ => ((field l).2.2 x hx).2)⟩

#print axioms native_sampled_velocity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
