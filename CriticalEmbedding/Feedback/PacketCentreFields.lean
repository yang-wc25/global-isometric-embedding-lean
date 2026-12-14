import CriticalEmbedding.Feedback.PhysicalSheetPrice
import CriticalEmbedding.Feedback.ColumnDefect

/-! Put the window into the mass of each charged physical node.
The chart positions are those of the original unweighted Gaussian
family. A node with zero window may subsequently be omitted. -/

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


theorem site_mass_mask (a : I) (r d : Pos) (W χ : X → ℝ) (x : X) (θ : Kθ) (u : ℝ) :
    G.siteMass pol T C degree a r d (fun v => W v * χ v) x θ u =
      W x * G.siteMass pol T C degree a r d χ x θ u := by
  unfold siteMass siteFactor
  ring

#print axioms site_mass_mask

namespace PacketPresentation
variable {G pol T C degree} {a : I} {d : {s:ℝ//0<s}}
  {key : Kθ → EuclideanSpace ℝ τ} {χ : CriticalEmbedding.E n → ℝ}
  (p : G.PacketPresentation pol T C degree a d key χ)


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {φ : Kθ → V} {L J : ℕ}

def centreFields (W : X → ℝ) (r : Pos) (compact : HasCompactSupport χ)
    (R : ∀ j : ↥(physicalLatticeSites (tsupport χ) compact r),
      PositiveMomentRule (samplingProbability G.law₀) φ L) (z : X) : ChartForm X :=
  ∑ j : ↥(physicalLatticeSites (tsupport χ) compact r),
    let x := physicalLatticeSite (r:ℝ) j.val
    ∑ l,
      let θ := (R j).node l
      G.siteMass pol T C degree a r d (fun y => W y * χ y) x θ ((R j).weight l) •
        ((G.plan a).family d x).chartMean (site.chart i) θ z

theorem packet_centres (W : X → ℝ) (r : Pos) (compact : HasCompactSupport χ)
    (R : ∀ j : ↥(physicalLatticeSites (tsupport χ) compact r),
      PositiveMomentRule (samplingProbability G.law₀) φ L)
    (hd : (d:ℝ) ≤ (G.plan a).cap)
    (nn : ∀ x θ, 0 ≤ G.historyWeight pol T C degree a d x θ) :
    let sites := physicalLatticeSites (tsupport χ) compact r
    EqOn (G.law₀.real univ • angularSiteSample sites r d R key (fun y => W y * χ y) p.packet)
      (centreFields (G:=G) (pol:=pol) (T:=T) (C:=C) (degree:=degree) (a:=a) (d:=d) W r compact R)
      (site.chart i).target := by
  intro sites z hz
  simp only [Pi.smul_apply,angularSiteSample,centreFields,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  let x := physicalLatticeSite (r:ℝ) j.val
  have h := p.packet_atom r hd nn x ((mem_physicalLatticeSites _ compact r j.val).mp j.property)
    ((R j).node l) ((R j).weight l) z hz
  rw [G.site_mass_mask,mul_smul,mul_smul,smul_comm (((r:ℝ)/d)^n) (W x),
    smul_comm (G.law₀.real univ) (W x)]
  exact congrArg (fun B => W x • B) h

#print axioms packet_centres

theorem packet_move_mask (W : X → ℝ) (r : Pos) (compact : HasCompactSupport χ)
    (R : ∀ j : ↥(physicalLatticeSites (tsupport χ) compact r),
      PositiveMomentRule (samplingProbability G.law₀) φ L)
    (hd : (d:ℝ) ≤ (G.plan a).cap)
    (nn : ∀ x θ, 0 ≤ G.historyWeight pol T C degree a d x θ)
    (price : ℝ) :
    let sites := physicalLatticeSites (tsupport χ) compact r
    let old := sampledFields (G:=G) (pol:=pol) (T:=T) (C:=C) (degree:=degree) (a:=a) (d:=d) r compact R
    let new := centreFields (G:=G) (pol:=pol) (T:=T) (C:=C) (degree:=degree) (a:=a) (d:=d) W r compact R
    ForcingJet J d univ univ (fun z =>
      W z • angularSiteSample sites r d R key χ p.packet z -
        angularSiteSample sites r d R key (fun y => W y * χ y) p.packet z) price →
    ForcingJet J d «D».domain «D».support
      ((fun z => W z • old z) - new) (G.law₀.real univ * price) := by
  intro sites old new jet
  let m := G.law₀.real univ
  let src := angularSiteSample sites r d R key χ p.packet
  let dst := angularSiteSample sites r d R key (fun y => W y * χ y) p.packet
  have scale := ForcingJet.scale isOpen_univ Subset.rfl m jet
  rw [abs_of_nonneg (show 0 ≤ m from measureReal_nonneg)] at scale
  have localBound : ForcingJet J d «D».domain «D».support
      (m • (fun z => W z • src z - dst z)) (m * price) :=
    ⟨scale.smooth.mono (subset_univ _),(scale.smooth.mono (subset_univ _)).of_le (by simp),
      scale.budget.2.1,fun k hk z _ => scale.budget.2.2 k hk z (mem_univ _)⟩
  apply ForcingJet.congr «D».openDomain «D».buffered localBound
  intro z hz
  have e : m • src z = old z := p.packet_sample r compact R hd nn («D».inside hz)
  have f : m • dst z = new z := p.packet_centres W r compact R hd nn («D».inside hz)
  change W z • old z - new z = m • (W z • src z - dst z)
  rw [smul_sub,smul_comm m (W z),e,f]

#print axioms packet_move_mask
end PacketPresentation
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
