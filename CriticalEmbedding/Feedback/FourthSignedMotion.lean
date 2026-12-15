import CriticalEmbedding.Feedback.FourthPlacedIncrement
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets

/-!
# The actual signed normal response before the fourth cost is taken

The three shifted quadratic increments are collected in the stress
space.  All three have the same frame and the same installation.  Thus
there is just one row solution, one genuine motion price, and one
signed residual on the actual material kernel, not three separate
unsigned accuracy hypotheses.
-/
noncomputable section
open Filter Set Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal Topology

namespace CriticalEmbedding.Convergence
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
namespace FourthPolarization

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Tensor" => TensorSection (I := IM) (M := M)
open NewBatch09 Installation.NativeAccelerationJets

set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 260000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance qcfChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance qcfChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance qcfFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])
local notation "Slab" => {x : ℝ // 0 < x}
local notation "Weight" => QuarticWeight n M
local notation "Field" => QuarticMeanField n M
variable {idx : Type v} [Fintype idx] {κ : Type*} [DecidableEq κ] [T2Space M] [CompactSpace M]
local notation "Site" => MixedPhysicalSite κ idx n M
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {k : ℕ} {F : M → CriticalEmbedding.E (criticalDim n)}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
variable (N : NormalMeanChart (n:=n) S k F e σ)

private abbrev sectorMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev sectorMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev sectorMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] sectorMapNorm sectorMapSeminorm sectorMapSpace

private abbrev sectorMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev sectorMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := sectorMapNorm A B
  infer_instance

attribute [local instance 2300] sectorMapOpNorm sectorMapTopology

private abbrev sectorDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] sectorDualSeminorm

private abbrev sectorFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev sectorFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] sectorFormNorm sectorFormSeminorm

private abbrev sectorFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] sectorFormSpace

private abbrev sectorStressReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2400] sectorStressReaderNorm

private abbrev sectorGramTargetTopology (n : ℕ) :
    TopologicalSpace ((E n →L[ℝ] E (criticalDim n)) →L[ℝ] ChartForm (E n)) :=
  sectorMapTopology (E n →L[ℝ] E (criticalDim n)) (ChartForm (E n))

attribute [local instance 2400] sectorGramTargetTopology

private def crossReader {n : ℕ} :
    (E n →L[ℝ] E (criticalDim n)) →L[ℝ] (E n →L[ℝ] E (criticalDim n)) →L[ℝ] ChartForm (E n) :=
  (LinearMap.mk₂ ℝ (fun (A B : E n →L[ℝ] E (criticalDim n)) ↦
    (innerSL ℝ (E := E (criticalDim n))).bilinearComp A B)
    (by intro A B «D»; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,inner_add_left])
    (by intro r A B; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,real_inner_smul_left])
    (by intro A B «D»; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,inner_add_right])
    (by intro r A B; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,real_inner_smul_right])).toContinuousBilinearMap
private theorem crossReader_norm :
    @Norm.norm _ (sectorMapOpNorm (X →L[ℝ] Y) ((X →L[ℝ] Y) →L[ℝ] ChartForm X)) (crossReader (n:=n)) ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro B
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖inner ℝ (A u) (B v)‖ ≤ 1*‖A‖*‖B‖*‖u‖*‖v‖
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (A.le_opNorm _) (B.le_opNorm _)
    (norm_nonneg _) (by positivity)).trans_eq (by ring))

def fourthForce (A B C : Weight) (z : X) : StrongDual ℝ S :=
  let V := fun T : Weight ↦ fderiv ℝ (T.field ∘ (e.symm : X → M)) z;
  -(integerFeedbackStressRead N.stress (crossReader (V A) (V C) +
    crossReader (V C) (V A) + crossReader (V B) (V B)))

/-- Calculate the genuine right hand side on every pair of tangent directions. -/
theorem fourthForce_apply (he : e ∈ maximalAtlas IM ∞ M) (A B C : Weight)
    {z : X} (hz : z ∈ N.domain) (u v : X) :
    fourthForce N A B C z (N.stress.symm (symmetricSquareProduct X u v)) =
      quarticPacketComponent e u v (quarticFourthForcing A B C) z := by
  let V := fun T : Weight ↦ fderiv ℝ (T.field ∘ (e.symm : X → M)) z
  have hv (T : Weight) (w : X) : V T w = weightChartVelocity e T.field z w := by
    have reg : ContMDiff IM IY ∞ T.field :=
      (QuarticPacketFamily.ofWeights (fun _ ↦ T)).field_smooth 0
    exact fderiv_chart_repr_apply T.field e he (N.inside hz)
      (reg.contMDiffAt.mdifferentiableAt (by simp)) w
  change -(integerFeedbackStressRead N.stress (crossReader (V A) (V C) +
    crossReader (V C) (V A) + crossReader (V B) (V B)) _) = _
  rw [integerFeedbackStressRead_product]
  let op := fun (T : Weight) (w : X) ↦ weightChartVelocity e T.field z w
  change -((inner ℝ (V A u) (V C v) + inner ℝ (V C u) (V A v) + inner ℝ (V B u) (V B v) +
    (inner ℝ (V A v) (V C u) + inner ℝ (V C v) (V A u) + inner ℝ (V B v) (V B u))) / 2) =
    -(inner ℝ (op A u) (op C v) + inner ℝ (op C u) (op A v) + inner ℝ (op B u) (op B v))
  rw [show inner ℝ (V A v) (V C u) = inner ℝ (V C u) (V A v) from real_inner_comm _ _,
    show inner ℝ (V C v) (V A u) = inner ℝ (V A u) (V C v) from real_inner_comm _ _,
    show inner ℝ (V B v) (V B u) = inner ℝ (V B u) (V B v) from real_inner_comm _ _]
  simp only [hv,op]
  ring

def fourthCost (m : ℕ) (a b c t : ℝ) : ℝ :=
  2^m * t * (‖integerFeedbackStressRead N.stress‖ *
    (2^m*a*c + 2^m*c*a + 2^m*b*b))

theorem fourth_cost {A B C : Weight} {cut : X → ℝ} {m : ℕ} {v : Slab}
    {a b c t : ℝ}
    (T : ForcingJet m v N.domain N.support cut t)
    (U : ForcingJet m v N.domain N.support (fderiv ℝ (A.field ∘ (e.symm : X → M))) a)
    (V : ForcingJet m v N.domain N.support (fderiv ℝ (B.field ∘ (e.symm : X → M))) b)
    (W : ForcingJet m v N.domain N.support (fderiv ℝ (C.field ∘ (e.symm : X → M))) c) :
    ForcingJet m v N.domain N.support (fun z ↦ cut z • fourthForce N A B C z)
      (fourthCost N m a b c t) := by
  have ac := ForcingJet.bilinear N.openDomain N.buffered (crossReader (n:=n)) (crossReader_norm (n:=n)) U W
  have ca := ForcingJet.bilinear N.openDomain N.buffered (crossReader (n:=n)) (crossReader_norm (n:=n)) W U
  have bb := ForcingJet.bilinear N.openDomain N.buffered (crossReader (n:=n)) (crossReader_norm (n:=n)) V V
  have both := ForcingJet.add N.openDomain N.buffered
    (ForcingJet.add N.openDomain N.buffered ac ca) bb
  have row := ForcingJet.linear N.openDomain N.buffered (integerFeedbackStressRead N.stress) both
  exact ForcingJet.product N.openDomain N.buffered T (ForcingJet.neg N.openDomain N.buffered row)

/-- The equality holds on every material stress, including the
unseen directions of the original chart. The demand, the original
state and both linear-in-B terms cancel before any absolute value. -/
theorem signed_displaced_force (he : e ∈ maximalAtlas IM ∞ M)
    (H : SymmetricTensorSection (I:=IM) (M:=M))
    (U : MixedPhysicalWeight κ n M) (B C : Weight) {t : ℝ} (positive : 0 < t)
    {z : X} (hz : z ∈ N.domain) :
    let Δ := fun x y ↦ gramStress N U.weight z - gramStress N (displaced U B C x y).weight z
    fourthForce N U.weight B C z = project t
      (Δ (2*t) (2*Real.sqrt t)) (Δ (2*t) (-2*Real.sqrt t)) (Δ (-2*t) 0) := by
  intro Δ
  let L := fourthForce N U.weight B C z - project t
    (Δ (2*t) (2*Real.sqrt t)) (Δ (2*t) (-2*Real.sqrt t)) (Δ (-2*t) 0)
  let Q := L.toLinearMap.comp N.stress.symm.toLinearMap
  have kill : Q.comp (symmetricSquareQuotient X) = 0 := by
    apply TensorProduct.ext'
    intro u v
    let G := fun W : M → Y ↦ inner ℝ (weightChartVelocity e W z u) (weightChartVelocity e W z v)
    let d := quarticPacketComponent e u v H.val z
    let c := N.stress.symm (symmetricSquareProduct X u v)
    have inc (x y : ℝ) : Δ x y c = G U.weight.field - G (displaced U B C x y).weight.field := by
      change gramStress N U.weight z c - gramStress N (displaced U B C x y).weight z c = _
      dsimp only [c]
      rw [gramStress_apply N he U.weight hz u v,gramStress_apply N he _ hz u v] <;> rfl
    have eq : quarticPacketComponent e u v (quarticFourthForcing U.weight B C) z =
        project t (d - G (plus t U.weight B C)) (d - G (reflected t U.weight B C))
          (d - G (axis t U.weight C)) :=
      projection positive H U.weight B C (e.symm z) (inverseChartTangent e z u) (inverseChartTangent e z v)
    change fourthForce N U.weight B C z c - project t
      (Δ (2*t) (2*Real.sqrt t) c) (Δ (2*t) (-2*Real.sqrt t) c) (Δ (-2*t) 0 c) = (0:ℝ)
    rw [inc,inc,inc]
    dsimp only [c]
    rw [fourthForce_apply N he U.weight B C hz u v,eq]
    simp only [displaced_field,plus,reflected,axis,zero_smul,add_zero,project,smul_eq_mul]
    ring
  have desc (p : SymmetricSquare X) : Q p = 0 := by
    induction p using Submodule.Quotient.induction_on with
    | _ p => exact DFunLike.congr_fun kill p
  ext q
  apply sub_eq_zero.mp
  have h := desc (N.stress q)
  change L (N.stress.symm (N.stress q)) = 0 at h
  rw [N.stress.symm_apply_apply] at h
  exact h

section Placed

def observedWidth (L : Site) : Slab := ⟨L.δ,Real.rpow_pos_of_pos L.positive _⟩

theorem scaled_strain (L : Site) (P : M → Y) (x : M) (u v : TangentSpace IM x) :
    linearStrain (I:=IM) L.σ L.reference P x u v =
      linearStrain (I:=IM) L.slope L.G P x u v := by
  have mov : actualVelocity (I:=IM) L.G x =
      (L.scale:ℝ)⁻¹ • actualVelocity (I:=IM) L.reference x := by
    unfold MixedPhysicalSite.G actualVelocity
    rw [ambientDerivative_const_rescale L.reference L.smooth]
  let op := fun (F : M → Y) (a : TangentSpace IM x) ↦ actualVelocity (I:=IM) F x a
  let R := fun (F : M → Y) (s : ℝ) ↦ s⁻¹ *
    (inner ℝ (op F u) (op P v) + inner ℝ (op P u) (op F v))
  change R L.reference ((L.scale:ℝ)*L.slope) = R L.G L.slope
  unfold R op
  rw [mov,mul_inv_rev]
  simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
  ring

def fourthProjection (L : Site) (o : idx)
    (R : NormalMeanChart S k L.G (L.chart o) L.slope)
    (U : MixedPhysicalWeight κ n M) (B C : Weight) (b : idx) (u v z : X) : ℝ :=
  let t := L.δ^3
  let Δ := fun x y ↦ projectedPulse L U (displaced U B C x y) o R b z u v
  project t (Δ (2*t) (2*Real.sqrt t)) (Δ (2*t) (-2*Real.sqrt t)) (Δ (-2*t) 0)

variable (L : MixedPhysicalSite κ idx n M) (o : idx) (R : NormalMeanChart S k L.G (L.chart o) L.slope)
local notation "e₀" => L.chart o
local notation "Fc" => (L.G ∘ ((e₀).symm : X → M))
local notation "cols" => (fun (i : Fin k) (x : X) ↦ R.frame x (EuclideanSpace.single i 1))
local notation "entry" => normalRowEntryMap L.slope Fc cols

/-- Only prices of the original three velocities and raw geometric
objects on the actual support. No auxiliary solve or estimate for an
unknown fourth field. -/
def patchPrice (A B C : Weight) (χ : M → ℝ) (J : ℕ) (cap : ℝ) : Prop :=
  let v := observedWidth L
  ∃ (upper lower frame a b c t r : ℝ) (row : Fin k → ℝ),
    0 < lower ∧
    (∀ z ∈ R.support, entry z ∈ FirstJetClass.firstJets upper lower) ∧
    (∀ i, WeightedJetBound (J+1) v R.support
      (normalizedNormalShapeRow L.slope Fc (cols i)) (row i)) ∧
    JetBudget (J+1) v R.domain R.support R.frame frame ∧
    ForcingJet (J+1) v R.domain R.support (χ ∘ ((e₀).symm : X → M)) t ∧
    ForcingJet (J+1) v R.domain R.support (fderiv ℝ (A.field ∘ ((e₀).symm : X → M))) a ∧
    ForcingJet (J+1) v R.domain R.support (fderiv ℝ (B.field ∘ ((e₀).symm : X → M))) b ∧
    ForcingJet (J+1) v R.domain R.support (fderiv ℝ (C.field ∘ ((e₀).symm : X → M))) c ∧
    WeightedJetBound (J+1) v R.support
      (fun z ↦ metricKernelProjection (R.metric z) (R.row z)) r ∧
    let f := fourthCost R (J+1) a b c t
    let fee := ‖normalMeanStressReader R.stress‖*(f+2^(J+1)*f*r)
    let p := 2^(J+1)*(2^(J+1)*frame*1)*halfCoefficientJetBudget (J+1) lower
      (‖bilinearEntries n‖*∑ i,row i) (‖bilinearEntries n‖*fee)
    max p ((normalMeanChartPrice L J : ℝ) * (p/L.δ)) ≤ cap

theorem fourth_patch (U₀ : MixedPhysicalWeight κ n M) (B C : Weight) (χ : M → ℝ) {J : ℕ} {cap : ℝ}
    (buy : patchPrice L o R U₀.weight B C χ J cap)
    (inside : tsupport χ ⊆ (e₀).symm '' R.support)
    (window : (e₀).symm '' R.support ⊆ L.window o) :
    ∃ P : Field, tsupport P.field ⊆ tsupport χ ∧
      ∀ b z, z ∈ L.obs b →
        NativePacketBound (L.chart b) z J L.δ P.field cap ∧
        ∀ᶠ w in 𝓝 z, ∀ u v : X,
          χ ((L.chart b).symm w) *
            quarticPacketComponent (L.chart b) u v (quarticFourthForcing U₀.weight B C) w -
            quarticPacketComponent (L.chart b) u v (linearStrain (I:=IM) L.σ L.reference P.field) w =
            χ ((L.chart b).symm w) * fourthProjection L o R U₀ B C b u v w := by
  have he (i : idx) : L.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) (L.center i) L.scale
  have smooth : ContMDiff IM IY ∞ L.G := contMDiff_const_rescale _ L.smooth _
  obtain ⟨upper,lower,f,a,b',c,t,r,row,low,floor,rows,columns,mask,hA,hB,hC,kernel,price⟩ := buy
  have paid := fourth_cost R (A:=U₀.weight) (B:=B) (C:=C) mask hA hB hC
  let cut := χ ∘ ((e₀).symm : X → M)
  have off (y : X) (hy : y ∈ R.domain) (miss : y ∉ R.support) : cut y = 0 := by
    by_contra nz
    obtain ⟨w,hw,eq⟩ := inside (subset_tsupport _ (show χ ((e₀).symm y) ≠ 0 from nz))
    have same : w = y := (e₀).symm.injOn (R.inside (R.buffered hw)) (R.inside hy) eq
    exact miss (same ▸ hw)
  let T : NormalMeanChart S k L.G e₀ L.slope :=
    { R with
      forcing := fun y ↦ cut y • fourthForce R U₀.weight B C y
      forcingSmooth := paid.smooth
      vanishes := by intro y hy gone; rw [off y hy gone,zero_smul] }
  obtain ⟨P,support,germ⟩ := T.exists_placed (he o)
  have tight : tsupport P.field ⊆ tsupport χ := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    obtain ⟨y,hy,eq⟩ := support (subset_tsupport _ hx)
    subst x
    apply subset_tsupport
    change χ ((e₀).symm y) ≠ 0
    intro zero
    apply hx
    have put : P.field ((e₀).symm y) = T.position y := (germ y (R.buffered hy)).eq_of_nhds
    have gone : T.forcing y = 0 := by
      change χ ((e₀).symm y) • fourthForce R U₀.weight B C y = 0
      rw [zero,zero_smul]
    have co : metricRowCoefficient (T.metric y) (T.row y) (T.forcing y) = 0 := by
      rw [gone]
      ext v
      rfl
    rw [put,NormalMeanChart.position,NormalMeanChart.coefficient,co,smul_zero,map_zero,map_zero]
  refine ⟨P,tight,?_⟩
  let h := fourthCost R (J+1) a b' c t
  let fee := ‖normalMeanStressReader R.stress‖ * (h+2^(J+1)*h*r)
  let p := 2^(J+1)*(2^(J+1)*f*1)*halfCoefficientJetBudget (J+1) lower
    (‖bilinearEntries n‖*∑ i,row i) (‖bilinearEntries n‖*fee)
  change max p ((normalMeanChartPrice L J : ℝ) * (p/L.δ)) ≤ cap at price
  have bounds := RealizedNormalMean.placed_rowPart_native_jets_on_samples (J:=J)
    (v:=observedWidth L) T T.buffered row low floor rows columns paid.budget.2 kernel P germ
  have scalar : p ≤ cap := (le_max_left _ _).trans price
  have width : L.δ ≤ 1 := Real.rpow_le_one L.positive.le L.small L.exponent_nonneg
  intro b z hz
  have target : z ∈ (L.chart b).target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
  refine ⟨⟨?_,?_⟩,?_⟩
  · refine le_trans ?_ scalar
    by_cases hit : (L.chart b).symm z ∈ (e₀).symm '' R.support
    · obtain ⟨y,hy,same⟩ := hit
      rw [← same]
      simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul,Function.comp_apply] using
        bounds.1.budget.2.2 0 (Nat.zero_le _) y hy
    · rw [image_eq_zero_of_notMem_tsupport (show (L.chart b).symm z ∉ tsupport P.field from
        fun member ↦ hit (support member)),norm_zero]
      exact bounds.1.budget.2.1
  · intro l hl
    rw [iteratedFDerivWithin_of_isOpen _ (L.chart b).open_target target]
    exact (placedNormalMean_observed_on_samples L o T P (v:=observedWidth L)
      width window support Subset.rfl bounds.2 b z hz l hl).trans ((le_max_right _ _).trans price)
  let d := L.chart b
  filter_upwards [d.open_target.mem_nhds target] with w hw
  intro u v
  have normalized :
      quarticPacketComponent d u v (linearStrain (I:=IM) L.σ L.reference P.field) w =
      quarticPacketComponent d u v (linearStrain (I:=IM) L.slope L.G P.field) w :=
    scaled_strain L P.field _ _ _
  rw [normalized]
  by_cases cover : d.symm w ∈ (e₀).symm '' R.support
  · let y := e₀ (d.symm w)
    let Z := fderiv ℝ ((e₀ : M → X) ∘ (d.symm : X → M)) w
    have src : d.symm w ∈ (e₀).source ∧ y ∈ R.domain := by
      obtain ⟨v',hv,eq⟩ := cover
      change _ ∧ e₀ (d.symm w) ∈ R.domain
      rw [← eq,(e₀).right_inv (R.inside (R.buffered hv))]
      exact ⟨(e₀).map_target (R.inside (R.buffered hv)),R.buffered hv⟩
    have state : cut y = χ (d.symm w) := congrArg χ ((e₀).left_inv src.1)
    have row := fourthForce_apply R (he o) U₀.weight B C src.2 (Z u) (Z v)
    have vel (W : M → Y) (a : X) : weightChartVelocity d W w a =
        weightChartVelocity e₀ W y (Z a) :=
      weightChartVelocity_chart_transition e₀ d (he o) (he b) W w a hw src.1
    have shift : quarticPacketComponent d u v (quarticFourthForcing U₀.weight B C) w =
        quarticPacketComponent e₀ (Z u) (Z v) (quarticFourthForcing U₀.weight B C) y := by
      change -(inner ℝ (weightChartVelocity d U₀.weight.field w u) (weightChartVelocity d C.field w v) +
        inner ℝ (weightChartVelocity d C.field w u) (weightChartVelocity d U₀.weight.field w v) +
        inner ℝ (weightChartVelocity d B.field w u) (weightChartVelocity d B.field w v)) = _
      rw [vel,vel,vel,vel,vel,vel] <;> rfl
    have strain : quarticPacketComponent d u v (linearStrain (I:=IM) L.slope L.G P.field) w =
        quarticPacketComponent e₀ (Z u) (Z v) (linearStrain (I:=IM) L.slope L.G P.field) y := by
      change L.slope⁻¹ * (inner ℝ (weightChartVelocity d L.G w u) (weightChartVelocity d P.field w v) +
        inner ℝ (weightChartVelocity d P.field w u) (weightChartVelocity d L.G w v)) = _
      rw [vel,vel,vel,vel] <;> rfl
    let q := R.stress.symm (symmetricSquareProduct X (Z u) (Z v))
    let H := fourthForce R U₀.weight B C y
    have image : quarticPacketComponent e₀ (Z u) (Z v) (linearStrain (I:=IM) L.slope L.G P.field) y =
        cut y*H q - cut y*H (R.kernelPart y q) :=
      T.strain (P:=P) (he o) smooth L.slope_ne src.2 (germ y src.2) (Z u) (Z v)
    rw [shift,strain,← row,image]
    change χ (d.symm w)*H q - (cut y*H q - cut y*H (R.kernelPart y q)) = _
    rw [state,sub_sub_cancel]
    have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
    have geom := signed_displaced_force R (he o) L.demand U₀ B C (pow_pos dp 3) src.2
    dsimp only [H]
    rw [geom] <;> rfl
  · have gone := image_eq_zero_of_notMem_tsupport
      (show d.symm w ∉ tsupport χ from fun h ↦ cover (inside h))
    have zero := quarticMetricPath_off_support L.G P.field (d.symm w)
      (fun h ↦ cover (support h)) (inverseChartTangent d w u) (inverseChartTangent d w v)
    rw [deriv_actual_metric_path L.G P.field smooth P.smooth] at zero
    change χ (d.symm w) * quarticPacketComponent d u v (quarticFourthForcing U₀.weight B C) w -
        quarticPacketComponent d u v (linearStrain (I:=IM) L.slope L.G P.field) w =
        χ (d.symm w) * fourthProjection L o R U₀ B C b u v w
    rw [gone,zero_mul,zero_mul,zero_sub,neg_eq_zero]
    change L.slope⁻¹ * metricCrossTerm (I:=IM) L.G P.field (d.symm w)
      (inverseChartTangent d w u) (inverseChartTangent d w v) = 0
    rw [zero,mul_zero]

end Placed

private theorem motion_finset_on {J : Type*} (S : Finset J) (P : J → Field) (e : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) {z : X} (hz : z ∈ e.target)
    {δ : ℝ} (K : J → ℝ) (hd : 0 ≤ δ) {m : ℕ}
    (paid : ∀ a ∈ S, NativePacketBound e z m δ (P a).field (K a)) :
    NativePacketBound e z m δ (finiteNormalMean S P).field (∑ i ∈ S, K i) := by
  let f := fun a ↦ (P a).field ∘ (e.symm : X → M)
  have same : (finiteNormalMean S P).field ∘ (e.symm : X → M) = ∑ a ∈ S, f a := by
    funext y
    simp [finiteNormalMean,f,Function.comp_def,Finset.sum_apply]
  constructor
  · change ‖((finiteNormalMean S P).field ∘ (e.symm : X → M)) z‖ ≤ _
    rw [same,Finset.sum_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ (paid i hi).1)
  intro j hj
  have reg (a : J) (_ : a ∈ S) :
      ContDiffAt ℝ (j+1:ℕ) (f a) z :=
    ((((P a).smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).contDiffAt
      (e.open_target.mem_nhds hz)).of_le (by simp)
  rw [same,iteratedFDerivWithin_of_isOpen _ e.open_target hz,iteratedFDeriv_sum_apply reg]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hd _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  rw [← iteratedFDerivWithin_of_isOpen _ e.open_target hz]
  exact (paid a ha).2 j hj

/-- Only pay active physical cuts, never the cardinality of the atlas. -/
def activeCap (χ : M → ℝ) (a : ℝ) (x : M) : ℝ := by
  classical
  exact if x ∈ tsupport χ then a else 0

/-- Expose the exact, signed residual on the original installation:
all nonkernel rows have been paid by the concrete physical position.
This equality is on an actual neighbourhood, not only at the centre. -/
theorem fourth_germ (L : Site) (U₀ : MixedPhysicalWeight κ n M) (B C : Weight)
    (R : ∀ o, NormalMeanChart S k L.G (L.chart o) L.slope)
    (χ : idx → M → ℝ) (cap : idx → ℝ) {J : ℕ}
    (buy : ∀ o, patchPrice L o (R o) U₀.weight B C (χ o) J (cap o))
    (inside : ∀ o, tsupport (χ o) ⊆ (L.chart o).symm '' (R o).support)
    (window : ∀ o, (L.chart o).symm '' (R o).support ⊆ L.window o)
    (partition : ∀ w, ∑ o, χ o w = 1) :
    ∃ P : Field, ∀ b z, z ∈ L.obs b →
      NativePacketBound (L.chart b) z J L.δ P.field (∑ i, activeCap (χ i) (cap i) ((L.chart b).symm z)) ∧
      ∀ u v : X, error (L.chart b) u v (quarticFourthForcing U₀.weight B C) L.reference P.field L.σ =ᶠ[𝓝 z]
        fun w ↦ ∑ i, χ i ((L.chart b).symm w) * fourthProjection L i (R i) U₀ B C b u v w := by
  classical
  choose P supp result using fun o ↦ fourth_patch L o (R o) U₀ B C (χ o) (buy o) (inside o) (window o)
  refine ⟨finiteNormalMean Finset.univ P,?_⟩
  intro b z hz
  have he : L.chart b ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
  have seen : z ∈ (L.chart b).target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
  refine ⟨motion_finset_on Finset.univ P _ he seen
    (fun i ↦ activeCap (χ i) (cap i) ((L.chart b).symm z)) (Real.rpow_nonneg L.positive.le _) ?_,?_⟩
  · intro i _
    by_cases hit : (L.chart b).symm z ∈ tsupport (χ i)
    · simpa only [activeCap,if_pos hit] using (result i b z hz).1
    · have miss : (L.chart b).symm z ∉ tsupport (P i).field := fun h ↦ hit (supp i h)
      simp only [activeCap,if_neg hit]
      constructor
      · rw [image_eq_zero_of_notMem_tsupport miss,norm_zero]
      intro t _
      rw [iteratedFDerivWithin_of_isOpen _ (L.chart b).open_target seen,
        placedNormalMean_zero_off L (P i) b z hz miss t,norm_zero,mul_zero]
  intro u v
  have jointly := Filter.eventually_all.mpr fun i ↦ (result i b z hz).2
  filter_upwards [jointly] with w h
  let d := L.chart b
  let H := quarticPacketComponent d u v (quarticFourthForcing U₀.weight B C) w
  let strain := fun i ↦ quarticPacketComponent d u v
    (linearStrain (I:=IM) L.σ L.reference (P i).field) w
  have sum : quarticPacketComponent d u v (linearStrain (I:=IM) L.σ L.reference
      (finiteNormalMean Finset.univ P).field) w = ∑ i, strain i :=
    (finite_normal_mean_strain Finset.univ P L.reference L.σ).2
      (d.symm w) (inverseChartTangent d w u) (inverseChartTangent d w v)
  change H - quarticPacketComponent d u v
    (linearStrain (I:=IM) L.σ L.reference (finiteNormalMean Finset.univ P).field) w = _
  rw [sum]
  calc
    H - ∑ i, strain i = ∑ i, (χ i (d.symm w)*H - strain i) := by
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,partition,one_mul]
    _ = _ := Finset.sum_congr rfl fun i _ ↦ h i u v


variable {ag : BufferedScalarAtlas idx n M}
  {c : idx → CriticalEmbedding.E n} {s : {x : ℝ // 0 < x}} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {r : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}

set_option maxHeartbeats 3200000 in
/-- Direct physical fourth packet from raw row data. The only
accuracy request is the *sum* of the projected fourth stresses at the
actual terminal width. In particular we do not require a paid solution
of three displaced second stages at their much stricter accuracy. -/
theorem physical_packet_of_fourth_projection
    (blocks : PhysicalTransferBlocks ag)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (book : 4*(16:ℝ) ≤ (blocks.block r).velocityPrice ∧
      4*16+(2:ℝ)^(blocks.block (r+1)).grade*(10*16^2) ≤ (blocks.block r).comparisonPrice) :
    let L := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ unit r sampling p windows
    let m := (blocks.block (r+1)).grade
    let h := L.amplitude
    let w := h^(blockExponent r + 2*(blockExponent r/8192))
    let solve := fun (i : Fin 4) (H : Tensor) (K : ℝ) (out : Set (QuarticWeight n M)) ↦
      QuarticComponentSolve L.chart L.obs i H L.reference m (Real.sqrt h) L.σ h L.δ K K out
    ∀ (U₀ : MixedPhysicalWeight κ n M) (B C : QuarticWeight n M), solve 0 0 1 {U₀.weight} →
      solve 1 (quarticSecondForcing L.demand U₀.weight) 5 {B} →
      solve 2 (quarticThirdForcing U₀.weight B) 5 {C} →
      ∀ (R : ∀ o, NormalMeanChart S k L.G (L.chart o) L.slope)
        (χ : idx → M → ℝ) (cap : idx → ℝ),
      (∀ o, patchPrice L o (R o) U₀.weight B C (χ o) (m+2) (cap o)) →
      (∀ o, tsupport (χ o) ⊆ (L.chart o).symm '' (R o).support) →
      (∀ o, (L.chart o).symm '' (R o).support ⊆ L.window o) →
      (∀ w', ∑ o, χ o w' = 1) →
      (∀ b z, z ∈ L.obs b → |Real.sqrt h|^4 *
        (∑ i, activeCap (χ i) (cap i) ((L.chart b).symm z)) ≤
          5 * (h^(2-1/40:ℝ)*w^(-(9/2):ℝ))) →
      (∀ b z, z ∈ L.obs b → ∀ j ≤ m, ∀ u v : X,
        Nonempty (QuarticComponentJet (fun y ↦ ∑ i, χ i ((L.chart b).symm y) *
          fourthProjection L i (R i) U₀ B C b u v y) z j w
          ((5 * h^(1/8:ℝ)) * (‖u‖ * ‖v‖)))) →
      PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r
        (blockExponent r/8192) p := by
  intro L m h w solve U₀ B C first second third R χ cap buy inside window partition move kernel
  obtain ⟨P,pay⟩ := fourth_germ L U₀ B C R χ cap buy inside window partition
  have hp : 0 < h := L.positive
  have positive : 0 < w := Real.rpow_pos_of_pos hp _
  have fit : w ≤ L.δ :=
    Real.rpow_le_rpow_of_exponent_ge hp L.small (by
      change blockExponent r+2*sampling.β ≤ blockExponent r+2*(blockExponent r/8192)
      linarith only [sampling.fine_width])
  let fee := fun b z ↦ ∑ i, activeCap (χ i) (cap i) ((L.chart b).symm z)
  let err := (5:ℝ) * h^(1/8:ℝ)
  let data : QuarticComponentData n idx 0 :=
    ⟨fun _ ↦ 0,fun _ _ _ ↦ 0,fun _ _ _ _ _ ↦ 0,fee,
      fun _ _ _ ↦ 0,fun _ _ _ ↦ err,fun _ _ _ _ ↦ 0⟩
  let modes : Fin 0 → QuarticModeField n M := fun j ↦ Fin.elim0 j
  let last := QuarticWeight.fromComponents data.wavelength P modes
  refine physicalQuarticPacketSolve_of_two_widths ag blocks c s hs g Fstar smooth μ hμ unit
    r sampling p windows U₀.weight B C last book first second third ?_
  refine ⟨0,data,{P},fun _ j ↦ {modes j},?_,?_,?_,⟨P,rfl,?_⟩,?_⟩
  · rintro T ⟨P',member,X',_,eq⟩
    have same : P' = P := member
    subst P'
    have unique : X' = modes := funext fun j ↦ Fin.elim0 j
    subst X'
    exact eq
  · intro i z seen
    simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change |Real.sqrt h|^4 * fee i z ≤ 5 * (h^(((3:ℝ)+1)/2-1/40)*w^(-3*(3:ℝ)/2))
    rw [show ((3:ℝ)+1)/2 = 2 by norm_num, show -3*(3:ℝ)/2 = -(9/2:ℝ) by norm_num]
    exact move i z seen
  · intro i z _ j _
    simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change |Real.sqrt h|^4 * (5 * h^(1/8:ℝ)) ≤ 5 * h^(2+1/8:ℝ)
    rw [abs_of_nonneg (Real.sqrt_nonneg h),show (Real.sqrt h)^4 = ((Real.sqrt h)^2)^2 by ring,
      Real.sq_sqrt hp.le, Real.rpow_add hp, Real.rpow_two]
    exact le_of_eq (by ring)
  · intro i z seen
    obtain ⟨motion,eq⟩ := pay i z seen
    refine ⟨⟨motion.1,?_⟩,?_⟩
    · intro j hj
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ positive.le fit j)
        (norm_nonneg _)).trans (motion.2 j hj)
    intro j hj a d
    simp only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
    change Nonempty (QuarticComponentJet
      (error (L.chart i) a d (quarticFourthForcing U₀.weight B C) L.reference P.field L.σ) z j w
      (err*(‖a‖*‖d‖)))
    obtain ⟨K⟩ := kernel i z seen j hj a d
    obtain ⟨O,hO,op,here⟩ := mem_nhds_iff.mp (eq a d)
    let Ω := O ∩ K.window
    have openΩ : IsOpen Ω := op.inter K.isOpen
    have hit : z ∈ Ω := ⟨here,K.mem⟩
    have same : EqOn (error (L.chart i) a d (quarticFourthForcing U₀.weight B C)
        L.reference P.field L.σ)
        (fun y ↦ ∑ l, χ l ((L.chart i).symm y) * fourthProjection L l (R l) U₀ B C i a d y)
        Ω := fun _ hy ↦ hO hy.1
    have old := K.reg.mono (show Ω ⊆ K.window from Set.inter_subset_right)
    refine ⟨⟨Ω,openΩ,hit,old.congr_of_mem (fun _ hw ↦ same hw) hit,?_⟩⟩
    rw [same.iteratedFDerivWithin (𝕜:=ℝ) j hit]
    exact K.restrict_bound openΩ hit
  · intro _ _ _ j
    exact Fin.elim0 j

#print axioms fourth_germ
#print axioms physical_packet_of_fourth_projection
end FourthPolarization
end CriticalEmbedding.Convergence
end
