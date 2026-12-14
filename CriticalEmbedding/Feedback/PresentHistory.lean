import CriticalEmbedding.Feedback.PacketPresentation

/-! Construct the finite sampling integrand directly from the original
coefficient extensions. An inverse for angular coordinates is only
required on the chosen material parameters. -/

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


def gradeData (data : ∀ (j : Fin (degree+1)) (a : I), G.Coefficients a (input j))
    (a : I) (j : Fin (degree+1)) : G.Coefficients a (history j.val).2 := by
  let b : Fin (degree+1) := ⟨degree-j.val,by omega⟩
  have eq : degree-b.val = j.val := by dsimp only [b]; omega
  have tie : input b = (history j.val).2 := by
    change (history (degree-b.val)).2 = _
    rw [eq]
  exact tie ▸ data b a

theorem density_sum (data : ∀ j a, G.Coefficients a (input j))
    (a : I) (d : Pos) (x : X)
    (live : ∀ j, ((d:ℝ),x) ∈ (G.gradeData pol T C degree data a j).buffer)
    (θ : Kθ) :
    (∑ j : Fin (degree+1), (d:ℝ)^j.val *
      (G.gradeData pol T C degree data a j).density (θ.val,((d:ℝ),x))) =
      G.historyDensity pol T C degree a d x θ := by
  let E := G.gradeData pol T C degree data a
  let z : «D».domain := ⟨x,(E 0).inside _ (live 0)⟩
  have start := G.mother_intensity pol a z (G.historyIntensity pol T C degree d)
  unfold historyDensity
  dsimp only
  dsimp only [z] at start
  rw [start, historyIntensity,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [(E j).certified _ (live j) θ]
  dsimp only
  simp only [z, mul_assoc]

#print axioms density_sum

def present_history (data : ∀ j a, G.Coefficients a (input j))
    (a : I) (d : Pos) (key : Kθ → Ang) (decode : Ang → P)
    (sd : ContDiff ℝ ∞ decode) (atKey : ∀ θ, decode (key θ) = θ.val)
    (χ : X → ℝ)
    (live : ∀ x ∈ tsupport χ, ∀ j, ((d:ℝ),x) ∈ (G.gradeData pol T C degree data a j).buffer)
    (full : ∀ z ∈ «D».support, ∀ x ∈ «D».domain,
      G.radius a d • siteOffset d z x ∈ tsupport (G.menu a).cutoff → χ x = 1) :
    G.PacketPresentation pol T C degree a d key χ := by
  let E := G.gradeData pol T C degree data a
  let lift := fun p : Ang × X => (decode p.1,((d:ℝ),p.2))
  have sl : ContDiff ℝ ∞ lift := (sd.comp contDiff_fst).prodMk (contDiff_const.prodMk contDiff_snd)
  let m := (E 0).raw ∘ lift
  let ρ := fun t => ∑ j : Fin (degree+1), (d:ℝ)^j.val * (E j).density (lift t)
  have sm : PolynomialMarkSmooth m := by
    have q := (E 0).smooth
    exact ⟨q.width.comp sl,q.weight.comp sl,q.frequency.comp sl,q.damping.comp sl,
      q.chirp.comp sl,fun j => (q.realCoeff j).comp sl,fun j => (q.imagCoeff j).comp sl⟩
  have sr : ContDiff ℝ ∞ ρ :=
    ContDiff.sum (fun j _ => contDiff_const.mul ((E j).smoothDensity.comp sl))
  refine ⟨fun x hx => (E 0).inside _ (live x hx 0),
    fun x hx => (E 0).placed _ ((E 0).centers x hx),full,m,sm,ρ,sr,?_,?_⟩
  · intro x hx θ
    simp only [m,Function.comp_apply,lift,atKey]
    exact (E 0).marks _ (live x hx 0) θ
  · intro x hx θ
    simp only [ρ,lift,atKey]
    exact G.density_sum pol T C degree data a d x (live x hx) θ

#print axioms present_history

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
