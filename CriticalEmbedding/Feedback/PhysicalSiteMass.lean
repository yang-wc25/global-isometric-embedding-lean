import CriticalEmbedding.Feedback.HistorySheet

/-! Restore the finite node masses against the original unweighted
physical Hermitian fields. The angular normalization and the spatial
cell volume are paid before taking square roots. -/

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


def siteFactor (a : I) (d : Pos) (χ : X → ℝ) (x : X) (θ : Kθ) : ℝ :=
  G.law₀.real univ * χ x * (G.weights a x θ : ℝ) * G.historyWeight pol T C degree a d x θ

def siteMass (a : I) (r d : Pos) (χ : X → ℝ) (x : X) (θ : Kθ) (u : ℝ) : ℝ :=
  ((r:ℝ)/d)^n * (u * G.siteFactor pol T C degree a d χ x θ)

theorem site_factor_positive (a : I) (d : Pos) (χ : X → ℝ) (x : X) (θ : Kθ)
    (nc : 0 ≤ χ x) (nn : 0 ≤ G.historyWeight pol T C degree a d x θ) :
    0 ≤ G.siteFactor pol T C degree a d χ x θ :=
  mul_nonneg (mul_nonneg (mul_nonneg measureReal_nonneg nc) (NNReal.coe_nonneg _)) nn

theorem site_mass_bound (a : I) (r d : Pos) (χ : X → ℝ) (x : X)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {μ : Measure Kθ} {φ : Kθ → V} {L : ℕ} (R : PositiveMomentRule μ φ L) (l : Fin L)
    {B : ℝ} (h : G.siteFactor pol T C degree a d χ x (R.node l) ∈ Icc (0:ℝ) B) :
    G.siteMass pol T C degree a r d χ x (R.node l) (R.weight l) ∈
      Icc (0:ℝ) (((r:ℝ)/d)^n * B) := by
  have upper : R.weight l ≤ 1 :=
    (Finset.single_le_sum (s:=Finset.univ) (f:=R.weight)
      (fun j _ => (R.positive j).le) (Finset.mem_univ l)).trans_eq R.total
  have first := pow_nonneg (div_nonneg r.property.le d.property.le) n
  exact ⟨mul_nonneg first (mul_nonneg (R.positive l).le h.1),
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left h.1 upper).trans h.2) first⟩

#print axioms site_factor_positive
#print axioms site_mass_bound

namespace PacketPresentation
variable {G pol T C degree} {a : I} {d : {s:ℝ//0<s}}
  {key : Kθ → EuclideanSpace ℝ τ} {χ : CriticalEmbedding.E n → ℝ}
  (p : G.PacketPresentation pol T C degree a d key χ)


theorem packet_atom (r : Pos) (hd : (d:ℝ) ≤ (G.plan a).cap)
    (nn : ∀ x θ, 0 ≤ G.historyWeight pol T C degree a d x θ)
    (x : X) (hx : x ∈ tsupport χ) (θ : Kθ) (u : ℝ) (z : X) (hz : z ∈ (site.chart i).target) :
    G.law₀.real univ • (((r:ℝ)/d)^n • (χ x • (u • p.packet ((key θ,x),siteOffset d z x)))) =
      G.siteMass pol T C degree a r d χ x θ u • ((G.plan a).family d x).chartMean (site.chart i) θ z := by
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  rw [p.packet_at_node hd nn x hx θ z hz]
  unfold historyNode
  rw [GlobalSamplingPrimary.chartMean_reweight _ _ (nn x)]
  simp only [smul_smul,siteMass,siteFactor]
  apply congrArg (fun s : ℝ => s • ((G.plan a).family d x).chartMean (site.chart i) θ z)
  ring

#print axioms packet_atom

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {φ : Kθ → V} {L : ℕ}

def sampledFields (r : Pos) (compact : HasCompactSupport χ)
    (R : ∀ j : ↥(physicalLatticeSites (tsupport χ) compact r),
      PositiveMomentRule (samplingProbability G.law₀) φ L) (z : X) : ChartForm X :=
  ∑ j : ↥(physicalLatticeSites (tsupport χ) compact r),
    let x := physicalLatticeSite (r:ℝ) j.val
    ∑ l,
      let θ := (R j).node l
      G.siteMass pol T C degree a r d χ x θ ((R j).weight l) •
        ((G.plan a).family d x).chartMean (site.chart i) θ z

theorem packet_sample (r : Pos) (compact : HasCompactSupport χ)
    (R : ∀ j : ↥(physicalLatticeSites (tsupport χ) compact r),
      PositiveMomentRule (samplingProbability G.law₀) φ L)
    (hd : (d:ℝ) ≤ (G.plan a).cap)
    (nn : ∀ x θ, 0 ≤ G.historyWeight pol T C degree a d x θ) :
    let sites := physicalLatticeSites (tsupport χ) compact r
    EqOn (G.law₀.real univ • angularSiteSample sites r d R key χ p.packet)
      (sampledFields (G:=G) (pol:=pol) (T:=T) (C:=C) (degree:=degree) (a:=a) (d:=d) r compact R)
      (site.chart i).target := by
  intro sites z hz
  simp only [Pi.smul_apply,angularSiteSample,sampledFields,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  exact p.packet_atom r hd nn _ ((mem_physicalLatticeSites _ compact r j.val).mp j.property)
    ((R j).node l) ((R j).weight l) z hz

#print axioms packet_sample
end PacketPresentation
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
