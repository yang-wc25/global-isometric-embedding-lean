import CriticalEmbedding.Feedback.NativeHarmonicSampledPackets
import CriticalEmbedding.Feedback.NativeHarmonicSampledPlacement
import CriticalEmbedding.Feedback.NativeHarmonicSampledRows

/-!
# Realization of the sampled packet on its material chart

The forced normal row is used once, on the distinguished edge of
the finite family. The stress error is estimated after summation.
Both displacements and the entire complex velocity are read from
that same pair of physical maps.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09 Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Paper.SymmetricSquareNorms SignedPencils.P04
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open scoped Classical BigOperators ContDiff Topology TensorProduct NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

variable {n dim : ℕ} {L M : Type*} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Q" => CriticalEmbedding.E dim
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M

/-- The chart factor is selected before the actual site, its scale
and the material sheet. -/
def nativeSampledPacketFee (atlas : BufferedScalarAtlas L n M)
    (window : L → Set M) (closed : ∀ i, IsClosed (window i))
    (inside : ∀ i, window i ⊆ (atlas.chart i).source) (J : ℕ) (clock : ℝ) : ℝ≥0 :=
  let t := native_sampled_packets atlas window closed inside J clock
  ⟨t.choose,zero_le_one.trans t.choose_spec.1⟩

/-- Sum the whole triangular family of homogeneous displacements together
with the single forced normal part. Use the material owner's two rows,
the original phase, and the same residual bound for every observer. -/
theorem native_sampled_owner_sum
    {J ord : ℕ} (site : Site) (o : L)
    (N : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (c : X) (hc : c ∈ N.domain) (d mesh : Pos)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X)
    (φ : Letter → X → ℝ) (waves : Letter → ℝ) (label : Letter →₀ ℤ)
    (rows : (X → StrongDual ℝ S) × (X → StrongDual ℝ S))
    {Ω Z O K window : Set X} (op : IsOpen O) (sub : O ⊆ Ω)
    (target : Ω ⊆ (site.chart o).target) (sample : O ⊆ Z)
    (dom : O ⊆ N.domain) (room : O ⊆ window)
    (compact : IsCompact K) (carried : K ⊆ O)
    (inWindow : (site.chart o).symm '' O ⊆ site.window o)
    {ℓ Δ cG G₀ cG₁ G₁ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ h η rowCost clock price due : ℝ}
    (geo : PhysicalSourceRowGeometry N.stress site.slope
      (site.G ∘ ((site.chart o).symm : X → M)) N.frame
      (fun _ : X => ContinuousLinearMap.id ℝ Q) Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (physical : PhysicalSourceRowGeometry N.stress site.σ
      (site.reference ∘ ((site.chart o).symm : X → M)) N.frame
      (fun _ : X => ContinuousLinearMap.id ℝ Q) Ω Z ℓ Δ ord cG₁ G₁ R₀ R_B F₀ E₀)
    (order : J+1+1 ≤ ord) (fits : (d:ℝ) ≤ mesh) (narrow : (d:ℝ) ≤ ℓ)
    (small : (d:ℝ) ≤ 1) (fit : ℓ ≤ 2*τ) (cg : 0 < cG) (hg : 0 ≤ G₀)
    (bought : PurchasedNormalRowBounds N (N.metric c) ord window τ B₁ invoice)
    (right : ‖β‖ ≤ Bβ) (hf : ‖ξ‖ ≤ freq)
    (phase : EqOn (materialIntegerPhase label φ waves) (doubleVisitPhase d c ξ) O)
    (phaseJet : ForcingJet (J+1) ⟨(d:ℝ)^2,pow_pos d.property 2⟩ O O (doubleVisitPhase d c ξ) clock)
    (realPart : ForcingJet (J+1) d O O rows.1 rowCost)
    (imagPart : ForcingJet (J+1) d O O rows.2 rowCost)
    {Edges : Type} [Fintype Edges] [DecidableEq Edges] (first : Edges)
    (A B : Edges → SchwartzMap X ℂ) (a b : Edges → SchwartzMap X (StrongDual ℝ X))
    (gate : Edges → X → ℝ) (grade : Edges → ℕ) (solution value : Edges → ℝ)
    (reg : ∀ i, ContDiff ℝ ∞ (gate i)) (closed : ∀ i, HasCompactSupport (gate i))
    (held : ∀ i, tsupport (gate i) ⊆ K)
    (off : ∀ z ∈ O, z ∉ tsupport (gate first) → rows.1 z = 0 ∧ rows.2 z = 0)
    (high : ∀ i, J+1 ≤ grade i)
    (cut : ∀ i, ForcingJet (grade i+1) mesh O O (gate i) Cχ)
    (profiles : ∀ i, ∀ k ≤ grade i, RegisteredProfileCosts (grade i) k (A i) (B i) (a i) (b i)
      (solution i*h^(-η)*value i)) (pn : 0 ≤ price) :
    let e := site.chart o
    let G := site.reference ∘ (e.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ Q
    let shape := physicalMaterialShapeRow N.stress site.σ G N.frame str
    let proj := fun z => metricKernelProjection (N.metric c) (shape z)
    let width : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
    let actual := materialIntegerPhase label φ waves
    let cov := fun i => ordinaryReturnCovectors c d β actual (A i) (B i) (a i) (b i)
    let row := fun z v => (rows.1 z v : ℂ)+Complex.I*(rows.2 z v : ℂ)
    let signal := fun i z v =>
      (homogeneousStress N.stress G (fun w => gate i w • (cov i w).1) z v : ℂ) +
        Complex.I*(homogeneousStress N.stress G (fun w => gate i w • (cov i w).2) z v : ℂ)
    let lift := registeredFineSlowLiftPrice N.stress dim (J+1) cG G₀ Cχ freq Bβ B₁ invoice
    let forced := fun i => if i = first then rowCost else 0
    let normal := nativeSampledNormalPrice dim (J+1) B₁ invoice
    let speed := fun i => lift*(solution i*h^(-η)*(value i/(d:ℝ)^3))+normal (forced i)/(d:ℝ)^2
    let bill := registeredTerminalReaderPrice N.stress 1*price
    let packet := nativeSampledPacketFee site.atlas site.window site.closed site.inside J clock
    (∀ v : S, ForcingJet (J+1) width O O
      (fun z => 2*(∑ i, signal i z (proj z v))-actual z*row z (proj z v)) (price*‖v‖)) →
    (1+(2:ℝ)^J*(2*freq))*(∑ i, speed i) ≤ due →
    ∃ (U V : M → Y) (err : X → ChartForm X),
      ContMDiff IM IY ∞ U ∧ ContMDiff IM IY ∞ V ∧
      tsupport U ∪ tsupport V ⊆ e.symm '' O ∧
      0 ≤ bill ∧ ContDiffOn ℝ ∞ err O ∧
      (∀ z ∈ O, ∀ u v : X,
        quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference U) z -
          (actual z*integerReturnPrincipal N.stress rows u v z).re = err z u v) ∧
      (∀ k ≤ J+1, ∀ u v : X, ForcingJet k width O O (fun z => err z u v) (bill*‖u‖*‖v‖)) ∧
      (∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z J ((d:ℝ)^2) U ((packet:ℝ)*due) ∧
        NativePacketBound (site.chart b) z J ((d:ℝ)^2) V ((packet:ℝ)*due)) ∧
      ∀ (out : Weight) (col : Fin out.weight.count),
        let tab := WeightCarrierTable.integer out.weight out.label φ waves
        out.label col = label → out.weight.realField col = U → out.weight.imagField col = V →
        ForcingJet J d O O (fun z => (fullIntegerVelocityOperators tab e z (some col)).1) due ∧
        ForcingJet J d O O (fun z => (fullIntegerVelocityOperators tab e z (some col)).2) due := by
  intro e G str shape proj width actual cov row signal lift forced normal speed bill packet paid budget
  have chart : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have nonzero : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have smooth : ContDiffOn ℝ ∞ actual O := phaseJet.smooth.congr phase
  obtain ⟨U,V,err,_,_,_,_,representatives,ku,kv,su,sv,nb,regular,read,jets,_⟩ :=
    native_sampled_real_strain (J:=J+1) first site.reference site.smooth e chart N.stress (N.metric c)
      (N.positive c hc) nonzero N.frame str c d β actual A B a b gate rows op sub
      (sub.trans target) compact carried reg closed held smooth realPart.smooth imagPart.smooth
      off pn physical paid
  have place : tsupport (∑ i, U i) ∪ tsupport (∑ i, V i) ⊆ e.symm '' O :=
    (union_subset ku kv).trans (Set.image_mono carried)
  have part (T : X → StrongDual ℝ S) (fee : ForcingJet (J+1) d O O T rowCost) (i : Edges) :
      ForcingJet (J+1) d O O (if i = first then T else 0) (forced i) := by
    by_cases hi : i = first
    · simpa only [forced,if_pos hi] using fee
    · simp only [forced,if_neg hi]
      exact ForcingJet.zero
  have slow (i : Edges) : SlowPair J d c ξ O
      (U i ∘ (e.symm : X → M)) (V i ∘ (e.symm : X → M)) (speed i) :=
    native_sampled_slot_envelope (site:=site) (o:=o) (J:=J) (h:=h) (η:=η)
      (value:=value i) (solution:=solution i) N N.stress (N.metric c) c hc rfl rfl
      geo op sub target sample dom room order fits narrow small fit cg hg bought β ξ right hf
      (A i) (B i) (a i) (b i) (gate i) (high i) (cut i) (profiles i) actual phase _ _
      (part rows.1 realPart i) (part rows.2 imagPart i) (U i) (V i) (representatives i)
  refine ⟨_,_,err,su,sv,place,nb,regular,read,jets,?_,?_⟩
  · exact (native_sampled_packets site.atlas site.window site.closed site.inside J clock).choose_spec.2
      site.center site.scale site.smallScale o O op (sub.trans target) d c ξ freq small
      ((norm_nonneg ξ).trans hf) phaseJet U V speed due slow budget su sv
      (place.trans inWindow) place
  · intro out col tab named re im
    have fixed : EqOn (tab.phase col) (doubleVisitPhase d c ξ) O := by
      change EqOn (materialIntegerPhase (out.label col) φ waves) _ _
      rw [named]
      exact phase
    obtain ⟨left,rightJet⟩ := native_sampled_velocity tab e chart col c d ξ hf small op
      (sub.trans target) U V speed slow re im fixed
    exact ⟨left.increase budget,rightJet.increase budget⟩

#print axioms nativeSampledPacketFee
#print axioms native_sampled_owner_sum

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
