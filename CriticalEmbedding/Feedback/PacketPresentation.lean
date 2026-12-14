import CriticalEmbedding.Feedback.HistoryNode
import CriticalEmbedding.Feedback.SimultaneousSampling

/-! Realize the same material node at each angular coordinate.
Only the primitive mark and its scalar density are extended.
The centre window is one wherever the observation sees a packet. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace




variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,X)
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
variable (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ)
local notation "table" => (G.table pol)
local notation "history" => constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) C (G.table pol).operator
local notation "input" => (fun q : Fin (degree+1) ↦ (history (degree-q.val)).2)



variable {τ : Type*} [Fintype τ]
local notation "Ang" => EuclideanSpace ℝ τ
local notation "Wide" => (Ang × X) × X


structure PacketPresentation (a : I) (d : Pos) (key : Kθ → Ang) (χ : X → ℝ) where
  inside : tsupport χ ⊆ «D».domain
  active : ∀ x ∈ «D».domain, x ∈ (G.plan a).tube.centerWindow
  plateau : ∀ z ∈ «D».support, ∀ x ∈ «D».domain,
    G.radius a d • siteOffset d z x ∈ tsupport (G.menu a).cutoff → χ x = 1
  mark : Ang × X → PolynomialMark (Fin (G.menu a).size) n (criticalDim n)
  smooth : PolynomialMarkSmooth mark
  density : Ang × X → ℝ
  regular : ContDiff ℝ ∞ density
  marks : ∀ x ∈ tsupport χ, ∀ θ : Kθ, mark (key θ,x) = (G.menu a).mark θ ((d:ℝ),x)
  paid : ∀ x ∈ tsupport χ, ∀ θ : Kθ, density (key θ,x) = G.historyDensity pol T C degree a d x θ

namespace PacketPresentation
variable {G pol T C degree} {a : I} {d : {s:ℝ//0<s}}
  {key : Kθ → EuclideanSpace ℝ τ} {χ : CriticalEmbedding.E n → ℝ}
  (p : G.PacketPresentation pol T C degree a d key χ)

def packet (w : Wide) : ChartForm X :=
  p.density w.1 • G.observedSlots a d (p.mark w.1) w.2

theorem packet_smooth : ContDiff ℝ ∞ p.packet := by
  let U := G.menu a
  apply (p.regular.comp contDiff_fst).smul
  apply (normalMeanStressReader «D».stress).contDiff.comp
  apply «D».ofNativeSlots.contDiff.comp
  apply contDiff_pi.mpr
  intro j
  exact PolynomialMark.cutSlot_joint p.mark p.smooth U.cutoff U.regularCutoff U.coordinate
    U.grade U.multi (fun _ => G.radius a d) contDiff_const (nativeSlotBasis n j.1) (nativeSlotBasis n j.2)

#print axioms packet_smooth

theorem packet_at_node (hd : (d:ℝ) ≤ (G.plan a).cap)
    (nn : ∀ x θ, 0 ≤ G.historyWeight pol T C degree a d x θ)
    (x : X) (hx : x ∈ tsupport χ) (θ : Kθ) (z : X) (hz : z ∈ (site.chart i).target) :
    p.packet ((key θ,x),siteOffset d z x) = G.historyNode pol T C degree a d x θ z := by
  unfold packet
  dsimp only
  rw [p.paid x hx,p.marks x hx]
  exact (G.history_node_slots pol T C degree a d hd x (p.active x (p.inside hx)) (nn x) θ z hz).symm

#print axioms packet_at_node

theorem cut_packet_at_node (hd : (d:ℝ) ≤ (G.plan a).cap)
    (nn : ∀ x θ, 0 ≤ G.historyWeight pol T C degree a d x θ)
    (x : X) (hx : x ∈ «D».domain) (θ : Kθ) (z : X) (hz : z ∈ «D».support) :
    χ x • p.packet ((key θ,x),siteOffset d z x) = G.historyNode pol T C degree a d x θ z := by
  have seen := «D».inside («D».buffered hz)
  by_cases lit : G.radius a d • siteOffset d z x ∈ tsupport (G.menu a).cutoff
  · have one := p.plateau z hz x hx lit
    have active : x ∈ tsupport χ := by
      apply subset_tsupport
      exact one.trans_ne one_ne_zero
    rw [one,one_smul,p.packet_at_node hd nn x active θ z seen]
  · have erased : G.historyNode pol T C degree a d x θ z = 0 := by
      rw [G.history_node_slots pol T C degree a d hd x (p.active x hx) (nn x) θ z seen,
        G.observed_slots_zero a d _ _ lit,smul_zero]
    by_cases inside : x ∈ tsupport χ
    · rw [p.packet_at_node hd nn x inside θ z seen,erased,smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport inside,zero_smul,erased]

#print axioms cut_packet_at_node

end PacketPresentation
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
