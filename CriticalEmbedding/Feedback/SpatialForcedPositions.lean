import CriticalEmbedding.Feedback.SlowSynthesis
import CriticalEmbedding.Endpoint.RegisteredReturnCovectors
import CriticalEmbedding.Feedback.SpatialOwnerHarmonic

/-! Restore the nonzero first row to the actual pair of physical fields.
Only the closed support of the original gate is charged for the phase.
The four source products vanish on the open exterior. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.PrimaryGaussianTransport Installation
  Correction.Phase1 Convergence Convergence.Smoothing Correction.IntegerCarriers SignedPencils.P04
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}

variable {n dim J ord : ℕ} {width : Pos} {O : Set (CriticalEmbedding.E n)}

/-- A representative may be estimated on a closed cutoff even if
the coefficient has no uniform bound on the surrounding open chart.
The other factor vanishes in a neighborhood of each exterior point. -/
private theorem owner_cut_product
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : ℝ} {f : CriticalEmbedding.E n → ℂ} {v : CriticalEmbedding.E n → V}
    {D₀ : Set (CriticalEmbedding.E n)} {gate : CriticalEmbedding.E n → ℝ}
    (op : IsOpen O) (domain : O ⊆ D₀) (read : ℂ →L[ℝ] ℝ)
    (charged : ForcingJet J width D₀ (tsupport gate) f A)
    (jet : ForcingJet J width O O v B)
    (off : ∀ z ∈ O, z ∉ tsupport gate → v z = 0) :
    ForcingJet J width O O (fun z ↦ read (f z) • v z) ((2:ℝ)^J*(‖read‖*A)*B) := by
  let samples := O ∩ tsupport gate
  have cut : ForcingJet J width O samples f A :=
    ⟨charged.smooth.mono domain,charged.budget.1.mono domain,charged.budget.2.1,
      fun k hk z hz ↦ charged.budget.2.2 k hk z hz.2⟩
  have row : ForcingJet J width O samples v B :=
    ⟨jet.smooth,jet.budget.1,jet.budget.2.1,fun k hk z hz ↦ jet.budget.2.2 k hk z hz.1⟩
  have raw := ForcingJet.product op inter_subset_left
    (ForcingJet.linear op inter_subset_left read cut) row
  refine ⟨raw.smooth,raw.budget.1,raw.budget.2.1,?_⟩
  intro k hk z hz
  by_cases active : z ∈ tsupport gate
  · exact raw.budget.2.2 k hk z ⟨hz,active⟩
  have outside : (fun y ↦ read (f y) • v y) =ᶠ[𝓝 z] fun _ ↦ (0:V) := by
    filter_upwards [op.mem_nhds hz,(isClosed_tsupport gate).isOpen_compl.mem_nhds active]
      with y hy hy'
    rw [off y hy hy',smul_zero]
  rw [(outside.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,
    norm_zero,mul_zero]
  exact raw.budget.2.1

def ownerPairForceFee (J : ℕ) (C A : ℝ) : ℝ :=
  (2:ℝ)^J*(‖Complex.reCLM‖*C)*A + (2:ℝ)^J*(‖Complex.imCLM‖*C)*A

def ownerPairNormalFee (dim J : ℕ) (B I H : ℝ) : ℝ :=
  (2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*(|-(1/2:ℝ)| * H)*registeredCompFee J (max 1 B) I))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M → CriticalEmbedding.E (criticalDim n)}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  (N : NormalMeanChart S dim F e σ) (met : S ≃L[ℝ] StrongDual ℝ S)
  {window Ω : Set (CriticalEmbedding.E n)} {τ B I : ℝ}

private theorem owner_forced_slot
    (op : IsOpen O) (dom : O ⊆ N.domain) (inside : O ⊆ window)
    (fit : (width:ℝ) ≤ 2*τ) (order : J ≤ ord)
    (paid : PurchasedNormalRowBounds N met ord window τ B I)
    (positive : ∀ p : S, p ≠ 0 → 0 < met p p)
    (regular : ContDiffOn ℝ ∞ (F ∘ (e.symm : CriticalEmbedding.E n → M)) O)
    (cut : CriticalEmbedding.E n → CriticalEmbedding.E n)
    {T : CriticalEmbedding.E n → StrongDual ℝ S} {H P : ℝ}
    (fee : ForcingJet J width O O T H) :
    let ref := F ∘ (e.symm : CriticalEmbedding.E n → M)
    let str := fun _ : CriticalEmbedding.E n ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
    let slot := registeredSlotVector N.stress met σ ref N.frame str cut
    ForcingJet J width O O (slot 0) P →
    ForcingJet J width O O (slot T) (P+ownerPairNormalFee dim J B I H) := by
  intro ref str slot base
  have half := ForcingJet.scale op Subset.rfl (-(1/2:ℝ)) fee
  have normal := registered_fine_position_normal N met op dom inside fit order paid positive _ half
  apply ForcingJet.congr op Subset.rfl (ForcingJet.add op Subset.rfl base normal)
  intro z hz
  let row := physicalMaterialShapeRow N.stress σ ref N.frame str z
  let slow := homogeneousStress N.stress ref cut z
  have agree : N.row z = row :=
    normalChart_physical_shape N z (dom hz) (regular.contDiffAt (op.mem_nhds hz))
  have split : metricRowCoefficient met row (slow - (1/2:ℝ) • T z) =
      metricRowCoefficient met row slow + metricRowCoefficient met row ((-(1/2:ℝ)) • T z) := by
    apply ContinuousLinearMap.ext
    intro v
    let w := metricRowRightInverse met row v
    change slow w - (1/2:ℝ)*T z w = slow w + (-(1/2:ℝ))*T z w
    ring
  change registeredSlotVector N.stress met σ ref N.frame str cut T z =
    registeredSlotVector N.stress met σ ref N.frame str cut 0 z +
    N.frame z (registeredRiesz dim (metricRowCoefficient met (N.row z) ((-(1/2:ℝ)) • T z)))
  rw [agree]
  simp only [registeredSlotVector,Pi.zero_apply,smul_zero,sub_zero,str,ContinuousLinearMap.id_apply]
  change _ + N.frame z (registeredRiesz dim
    (metricRowCoefficient met row (slow - (1/2:ℝ) • T z))) = _
  rw [split,map_add,map_add,add_assoc] <;> rfl

/-- The restored positions are those in the supplied full
representatives. The two pure estimates must use the very same
cut covectors, chart, metric and phase at the requested order J.
In the packet application J is the observer order plus three. -/
theorem registered_owner_forced_positions
    (op : IsOpen O) (dom : O ⊆ N.domain) (inside : O ⊆ window) (solve : O ⊆ Ω)
    (fit : (width:ℝ) ≤ 2*τ) (order : J ≤ ord)
    (paid : PurchasedNormalRowBounds N met ord window τ B I)
    (positive : ∀ p : S, p ≠ 0 → 0 < met p p)
    (regular : ContDiffOn ℝ ∞ (F ∘ (e.symm : CriticalEmbedding.E n → M)) O)
    (gate : CriticalEmbedding.E n → ℝ)
    (cov : CriticalEmbedding.E n → CriticalEmbedding.E n × CriticalEmbedding.E n)
    (carrier : CriticalEmbedding.E n → ℂ)
    (R T : CriticalEmbedding.E n → StrongDual ℝ S)
    (U V U₀ V₀ : M → CriticalEmbedding.E (criticalDim n)) {C A P : ℝ}
    (phase : ForcingJet J width e.target (tsupport gate) carrier C)
    (realJet : ForcingJet J width O O R A) (imagJet : ForcingJet J width O O T A)
    (off : ∀ z ∈ Ω, z ∉ tsupport gate → R z = 0 ∧ T z = 0) :
    let ref := F ∘ (e.symm : CriticalEmbedding.E n → M)
    let str := fun _ : CriticalEmbedding.E n ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
    let price := P+ownerPairNormalFee dim J B I (ownerPairForceFee J C A)
    RegisteredSlotRepresentatives N.stress met σ ref N.frame str e Ω gate cov carrier R T U V →
    RegisteredSlotRepresentatives N.stress met σ ref N.frame str e Ω gate cov carrier 0 0 U₀ V₀ →
    ForcingJet J width O O (U₀ ∘ (e.symm : CriticalEmbedding.E n → M)) P →
    ForcingJet J width O O (V₀ ∘ (e.symm : CriticalEmbedding.E n → M)) P →
    ForcingJet J width O O (U ∘ (e.symm : CriticalEmbedding.E n → M)) price ∧
    ForcingJet J width O O (V ∘ (e.symm : CriticalEmbedding.E n → M)) price := by
  intro ref str price full purePair re im
  have target := dom.trans N.inside
  have deadR (z) (hz : z ∈ O) (gone : z ∉ tsupport gate) := (off z (solve hz) gone).1
  have deadT (z) (hz : z ∈ O) (gone : z ∉ tsupport gate) := (off z (solve hz) gone).2
  have first := ForcingJet.sub op Subset.rfl
    (owner_cut_product op target Complex.reCLM phase realJet deadR)
    (owner_cut_product op target Complex.imCLM phase imagJet deadT)
  have second := ForcingJet.add op Subset.rfl
    (owner_cut_product op target Complex.imCLM phase realJet deadR)
    (owner_cut_product op target Complex.reCLM phase imagJet deadT)
  let left := fun z ↦ gate z • (cov z).1
  let right := fun z ↦ gate z • (cov z).2
  let slot := registeredSlotVector N.stress met σ ref N.frame str
  have base₁ : ForcingJet J width O O (slot left 0) P := by
    apply ForcingJet.congr op Subset.rfl re
    intro z hz
    have same := purePair.1 (solve hz)
    simpa only [Pi.zero_apply,smul_zero,sub_zero,show
      (fun _ : CriticalEmbedding.E n ↦ (0 : StrongDual ℝ S)) = 0 from rfl] using same.symm
  have base₂ : ForcingJet J width O O (slot right 0) P := by
    apply ForcingJet.congr op Subset.rfl im
    intro z hz
    have same := purePair.2 (solve hz)
    simpa only [Pi.zero_apply,smul_zero,add_zero,show
      (fun _ : CriticalEmbedding.E n ↦ (0 : StrongDual ℝ S)) = 0 from rfl] using same.symm
  have real := owner_forced_slot N met op dom inside fit order paid positive regular left first base₁
  have imaginary := owner_forced_slot N met op dom inside fit order paid positive regular right
    (second.increase (le_of_eq (add_comm _ _))) base₂
  exact ⟨ForcingJet.congr op Subset.rfl real (full.1.mono solve),
    ForcingJet.congr op Subset.rfl imaginary (full.2.mono solve)⟩

#print axioms registered_owner_forced_positions

/-- Model quadratures are only auxiliary functions on the displayed
chart. Their cut covectors agree as functions, so even their derivatives
at the edge of the gate are those of the installed phase. -/
private theorem owner_model_columns
    (target : Ω ⊆ e.target)
    (gate : CriticalEmbedding.E n → ℝ)
    (actual model : CriticalEmbedding.E n → ℂ) (same : EqOn actual model (tsupport gate))
    (c : CriticalEmbedding.E n) (u : Pos)
    (β : Fin 2 → StrongDual ℝ (CriticalEmbedding.E n))
    (A B₀ : SchwartzMap (CriticalEmbedding.E n) ℂ)
    (a b : SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n))) :
    let ref := F ∘ (e.symm : CriticalEmbedding.E n → M)
    let str := fun _ : CriticalEmbedding.E n ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
    let cov := fun carrier ↦ ordinaryReturnCovectors c u β carrier A B₀ a b
    let reps := fun carrier ↦ RegisteredSlotRepresentatives N.stress met σ ref N.frame str e Ω
      gate (cov carrier) carrier 0 0
    ∃ U₀ V₀ : M → CriticalEmbedding.E (criticalDim n), reps actual U₀ V₀ ∧ reps model U₀ V₀ := by
  intro ref str cov reps
  let slot := registeredSlotVector N.stress met σ ref N.frame str
  let left := fun z ↦ gate z • (cov model z).1
  let right := fun z ↦ gate z • (cov model z).2
  let U₀ := (slot left 0) ∘ (e : M → CriticalEmbedding.E n)
  let V₀ := (slot right 0) ∘ (e : M → CriticalEmbedding.E n)
  have columns (f : CriticalEmbedding.E n → ℂ) (h : EqOn f model (tsupport gate)) :
      reps f U₀ V₀ := by
    have cut (z : CriticalEmbedding.E n) :
        gate z • (cov f z).1 = left z ∧ gate z • (cov f z).2 = right z := by
      by_cases hz : z ∈ tsupport gate
      · have atPoint : cov f z = cov model z := by
          unfold cov ordinaryReturnCovectors
          rw [h hz]
        rw [atPoint]
        exact ⟨rfl,rfl⟩
      · have gone := image_eq_zero_of_notMem_tsupport hz
        simp only [left,right,gone,zero_smul,and_self]
    have p : (fun z ↦ gate z • (cov f z).1) = left := funext fun z ↦ (cut z).1
    have q : (fun z ↦ gate z • (cov f z).2) = right := funext fun z ↦ (cut z).2
    constructor <;> intro z hz <;>
      simp only [U₀,V₀,Function.comp_apply,e.right_inv (target hz),p,q,Pi.zero_apply,
        smul_zero,sub_zero,add_zero] <;> rfl
  exact ⟨U₀,V₀,columns actual same,columns model (fun _ _ ↦ rfl)⟩

private theorem owner_rotated_positions
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : Pos} {H P : ℝ} (op : IsOpen O)
    (fit : (width:ℝ) ≤ 2*(u:ℝ))
    (model : CriticalEmbedding.E n → ℂ) (phase : ForcingJet J width O O model H)
    (U₀ V₀ re im : CriticalEmbedding.E n → Y)
    (left : ForcingJet J u O O re P) (right : ForcingJet J u O O im P)
    (rotation : ∀ z ∈ O, U₀ z = (model z).re • re z + (-(model z).im) • im z ∧
      V₀ z = (model z).im • re z + (model z).re • im z) :
    let fee := ownerPairForceFee J H ((2:ℝ)^J*P)
    ForcingJet J width O O U₀ fee ∧ ForcingJet J width O O V₀ fee := by
  intro fee
  have rePhase := ForcingJet.linear op Subset.rfl Complex.reCLM phase
  have imPhase := ForcingJet.linear op Subset.rfl Complex.imCLM phase
  have charged₁ := left.change_width_of_le_mul (delta:=width) (B:=2) (by norm_num) fit
  have charged₂ := right.change_width_of_le_mul (delta:=width) (B:=2) (by norm_num) fit
  have real := ForcingJet.add op Subset.rfl (ForcingJet.product op Subset.rfl rePhase charged₁)
    (ForcingJet.product op Subset.rfl (ForcingJet.neg op Subset.rfl imPhase) charged₂)
  have imaginary := ForcingJet.add op Subset.rfl (ForcingJet.product op Subset.rfl imPhase charged₁)
    (ForcingJet.product op Subset.rfl rePhase charged₂)
  exact ⟨ForcingJet.congr op Subset.rfl real fun z hz ↦ (rotation z hz).1,
    ForcingJet.congr op Subset.rfl (imaginary.increase (le_of_eq (add_comm _ _)))
      fun z hz ↦ (rotation z hz).2⟩

/-- Recover both positions of the actual forced solve from its purchased
Schwartz profiles and the two nonzero rows. Only the two scalar
phase jets at the square clock and equality on the gate are used.
The physical survey may run at twice that clock. -/
theorem registered_owner_profile_positions
    {κ L : Type*} [DecidableEq κ] [Fintype L] {site : MixedPhysicalSite κ L n M} {o : L}
    (chart : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (c : CriticalEmbedding.E n) (hc : c ∈ chart.domain) (tensor : chart.stress = j)
    (metric : chart.metric c = met)
    {Z : Set (CriticalEmbedding.E n)} {u mesh : Pos} {L₀ : ℕ}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ Cχ freq Bβ h₀ η H K : ℝ}
    (geo : PhysicalSourceRowGeometry chart.stress site.slope
      (site.G ∘ ((site.chart o).symm : CriticalEmbedding.E n → M))
      chart.frame (fun _ : CriticalEmbedding.E n ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (target : Ω ⊆ (site.chart o).target)
    (op : IsOpen O) (inside : O ⊆ Ω) (sample : O ⊆ Z)
    (dom : O ⊆ chart.domain) (room : O ⊆ window) (order : J+1 ≤ ord)
    (fits : (u:ℝ) ≤ mesh) (narrow : (u:ℝ) ≤ ℓ) (small : (u:ℝ) ≤ 1) (fit : ℓ ≤ 2*τ)
    (bounded : (width:ℝ) ≤ 2*τ) (clock : (width:ℝ) ≤ 2*(u:ℝ)^2)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds chart met ord window τ B I)
    (β : Fin 2 → StrongDual ℝ (CriticalEmbedding.E n)) (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    (right : ‖β‖ ≤ Bβ) (hf : ‖ξ‖ ≤ freq)
    (A B₀ : ℕ → SchwartzMap (CriticalEmbedding.E n) ℂ)
    (a b : ℕ → SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n)))
    (χ : ℕ → CriticalEmbedding.E n → ℝ) (grade : ℕ → ℕ) (solution : Fin (L₀+1) → ℝ)
    (vals : ℕ → ℝ) (i : Fin (L₀+1)) (hi : J ≤ grade i.val)
    (cut : ForcingJet (grade i.val+1) mesh O O (χ i.val) Cχ)
    (profiles : ∀ k ≤ grade i.val, RegisteredProfileCosts (grade i.val) k
      (A i.val) (B₀ i.val) (a i.val) (b i.val) (solution i*h₀^(-η)*((u:ℝ)^3*vals i.val)))
    (actual : CriticalEmbedding.E n → ℂ)
    (R T : CriticalEmbedding.E n → StrongDual ℝ S)
    (U V : M → CriticalEmbedding.E (criticalDim n))
    (realJet : ForcingJet J width O O R K) (imagJet : ForcingJet J width O O T K)
    (off : ∀ z ∈ Ω, z ∉ tsupport (χ i.val) → R z = 0 ∧ T z = 0) :
    let ob := site.chart o
    let angle := fun _ : Unit ↦ fun z ↦ ξ (z-c)
    let model := materialIntegerPhase (Finsupp.single () (2:ℤ)) angle (fun _ ↦ (u:ℝ)^2)
    let square : Pos := ⟨(u:ℝ)^2,sq_pos_of_pos u.2⟩
    let ref := site.reference ∘ (ob.symm : CriticalEmbedding.E n → M)
    let str := fun _ : CriticalEmbedding.E n ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
    let cov := fun f ↦ ordinaryReturnCovectors c u β f (A i.val) (B₀ i.val) (a i.val) (b i.val)
    let bill := solution i*h₀^(-η)*vals i.val
    let lift := registeredFineSlowLiftPrice j dim J cG G₀ Cχ freq Bβ B I
    let slow := lift*(u:ℝ)^2*bill
    let purePrice := ownerPairForceFee J ((2:ℝ)^J*H) ((2:ℝ)^J*slow)
    let price := purePrice+ownerPairNormalFee dim J B I (ownerPairForceFee J ((2:ℝ)^J*H) K)
    EqOn actual model (tsupport (χ i.val)) →
    ForcingJet J square O O model H →
    ForcingJet J square ob.target (tsupport (χ i.val)) actual H →
    RegisteredSlotRepresentatives chart.stress met site.σ ref chart.frame str ob Ω
      (χ i.val) (cov actual) actual R T U V →
    ForcingJet J width O O (U ∘ (ob.symm : CriticalEmbedding.E n → M)) price ∧
    ForcingJet J width O O (V ∘ (ob.symm : CriticalEmbedding.E n → M)) price := by
  intro ob angle model square ref str cov bill lift slow purePrice price same modelJet actualJet full
  obtain ⟨U₀,V₀,reps,modelReps⟩ := owner_model_columns chart met target (χ i.val)
    actual model same c u β (A i.val) (B₀ i.val) (a i.val) (b i.val)
  have modelInput : RegisteredSlotRepresentatives chart.stress (chart.metric c) site.σ ref
      chart.frame str ob Ω (χ i.val) (cov model) model 0 0 U₀ V₀ := by
    rw [metric]
    exact modelReps
  obtain ⟨re,im,leftFee,rightFee,rot⟩ := registered_fine_slow_fields
    (site:=site) (o:=o) (J:=J) (h₀:=h₀) (η:=η) (d₀:=u) (mesh:=mesh)
    chart j met c hc tensor metric geo op inside sample dom room order fits narrow small fit
    cg hg rows β ξ right hf A B₀ a b χ grade solution vals i hi cut profiles U₀ V₀ modelInput
  have fast := actualJet.change_width_of_le_mul (delta:=width) (B:=2) (by norm_num) clock
  have modelFast := modelJet.change_width_of_le_mul (delta:=width) (B:=2) (by norm_num) clock
  have ratio : (width:ℝ) ≤ 2*(u:ℝ) := by
    apply clock.trans
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left u.2.le small) (by norm_num)
  have pureJets := owner_rotated_positions op ratio model modelFast
    (U₀ ∘ (ob.symm : CriticalEmbedding.E n → M)) (V₀ ∘ (ob.symm : CriticalEmbedding.E n → M))
    re im leftFee rightFee rot
  have positive : ∀ p : S, p ≠ 0 → 0 < met p p := by
    rw [← metric]
    exact chart.positive c hc
  have regular : ContDiffOn ℝ ∞ ref O := by
    let divided := site.G ∘ (ob.symm : CriticalEmbedding.E n → M)
    have restore : ref = (site.scale:ℝ) • divided := by
      funext z
      exact (smul_inv_smul₀ site.scale.property.ne' (ref z)).symm
    rw [restore]
    exact (registered_slot_geometry geo inside sample order (u.2.trans_le narrow) u).smooth.const_smul (site.scale:ℝ)
  exact registered_owner_forced_positions chart met op dom room inside bounded
    ((Nat.le_succ J).trans order) rows positive regular (χ i.val) (cov actual) actual R T
    U V U₀ V₀ fast realJet imagJet off full reps pureJets.1 pureJets.2

#print axioms registered_owner_profile_positions

/-- The only contribution outside the scaled profile sum belongs
to the original first forced edge. No positivity of that sum is used. -/
private theorem owner_sum_positions {L₀ : ℕ}
    {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
    (op : IsOpen O) (fields : Fin (L₀+1) → M → CriticalEmbedding.E (criticalDim n))
    (unit extra : ℝ) (weight : Fin (L₀+1) → ℝ)
    (jets : ∀ i, ForcingJet J width O O
      (fields i ∘ (chart.symm : CriticalEmbedding.E n → M))
      (unit * weight i + if i = 0 then extra else 0)) :
    ForcingJet J width O O
      ((∑ i, fields i) ∘ (chart.symm : CriticalEmbedding.E n → M))
      (unit * (∑ i, weight i) + extra) := by
  have all := ForcingJet.sum op Subset.rfl Finset.univ
    (fun i ↦ fields i ∘ (chart.symm : CriticalEmbedding.E n → M))
    (fun i ↦ unit * weight i + if i = 0 then extra else 0) (fun i _ ↦ jets i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',
    if_pos (Finset.mem_univ (0:Fin (L₀+1)))] at all
  apply ForcingJet.congr op Subset.rfl all
  intro z _
  simp only [Function.comp_apply,Finset.sum_apply]

private theorem owner_edge_fee (dim J : ℕ) (B I C lift u x h y K : ℝ) (first : Prop)
    [Decidable first] :
    ownerPairForceFee J C ((2:ℝ)^J*(lift*u^2*(x*h*y))) +
      ownerPairNormalFee dim J B I (ownerPairForceFee J C (if first then K else 0)) =
    ownerPairForceFee J C ((2:ℝ)^J*lift)*u^2 * (x*(h*y)) +
      if first then ownerPairNormalFee dim J B I (ownerPairForceFee J C K) else 0 := by
  have base : ownerPairForceFee J C ((2:ℝ)^J*(lift*u^2*(x*h*y))) =
      ownerPairForceFee J C ((2:ℝ)^J*lift)*u^2 * (x*(h*y)) := by
    unfold ownerPairForceFee
    ring
  rw [base]
  split
  · rfl
  · simp only [ownerPairForceFee,ownerPairNormalFee,mul_zero,zero_mul,add_zero]

/-- Sum the actual representatives of the terminal placement. The
first forcing is retained once even for a vanishing homogeneous drive.
The phase is obtained on each cutoff from the original affine register.
This works with either the direct balance or the delayed balance. -/
theorem registered_owner_terminal_positions
    {L : Type*} [DecidableEq L] [Fintype L] [T2Space M] [CompactSpace M]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (o : L)
    (rim : MaterialPhaseCollar site.atlas site.window)
    (chart : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (c : CriticalEmbedding.E n) (hc : c ∈ chart.domain) (tensor : chart.stress = j)
    (metric : chart.metric c = met)
    {Z : Set (CriticalEmbedding.E n)} {u mesh d : Pos} {L₀ : ℕ}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ Cχ freq Bβ h₀ η K : ℝ}
    (geo : PhysicalSourceRowGeometry chart.stress site.slope
      (site.G ∘ ((site.chart o).symm : CriticalEmbedding.E n → M))
      chart.frame (fun _ : CriticalEmbedding.E n ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (target : Ω ⊆ (site.chart o).target)
    (op : IsOpen O) (inside : O ⊆ Ω) (sample : O ⊆ Z)
    (dom : O ⊆ chart.domain) (room : O ⊆ window) (order : J+1 ≤ ord)
    (fits : (u:ℝ) ≤ mesh) (narrow : (u:ℝ) ≤ ℓ) (small : (u:ℝ) ≤ 1) (fit : ℓ ≤ 2*τ)
    (bounded : (d:ℝ)^2 ≤ 2*τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds chart met ord window τ B I)
    (β : Fin 2 → StrongDual ℝ (CriticalEmbedding.E n)) (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    (right : ‖β‖ ≤ Bβ) (hf : ‖ξ‖ ≤ freq)
    (φ : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (key : ℕ ⊕ ℕ)
    (registered : φ key = (rim.affine site.center site.scale o ξ (-(ξ c))).phase)
    (period : wave key = (d:ℝ)^2) (k : ℤ) (hp : 0 < k) (hi : k ≤ 4)
    (pulse : (k:ℝ)*(u:ℝ)^2 = 2*(d:ℝ)^2)
    (A B₀ : Fin (L₀+1) → SchwartzMap (CriticalEmbedding.E n) ℂ)
    (a b : Fin (L₀+1) → SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n)))
    (χ : ℕ → CriticalEmbedding.E n → ℝ) (grade : ℕ → ℕ)
    (solution vals : Fin (L₀+1) → ℝ)
    (high : ∀ i : Fin (L₀+1), J ≤ grade i.val)
    (held : ∀ i : Fin (L₀+1), tsupport (χ i.val) ⊆ Ω)
    (covered : ∀ i : Fin (L₀+1), (site.chart o).symm '' tsupport (χ i.val) ⊆ rim.body o)
    (cut : ∀ i : Fin (L₀+1), ForcingJet (grade i.val+1) mesh O O (χ i.val) Cχ)
    (profiles : ∀ i : Fin (L₀+1), ∀ l ≤ grade i.val, RegisteredProfileCosts (grade i.val) l
      (A i) (B₀ i) (a i) (b i) (solution i*h₀^(-η)*((u:ℝ)^3*vals i)))
    (R T : CriticalEmbedding.E n → StrongDual ℝ S)
    (U V : Fin (L₀+1) → M → CriticalEmbedding.E (criticalDim n))
    (off : ∀ z ∈ Ω, z ∉ tsupport (χ 0) → R z = 0 ∧ T z = 0) :
    let ob := site.chart o
    let active := site.withMaterialPhases φ wave
    let actual := materialIntegerPhase (Finsupp.single key k) (active.phase o) (active.wavelength o)
    let δ : Pos := ⟨(d:ℝ)^2,sq_pos_of_pos d.2⟩
    let ref := site.reference ∘ (ob.symm : CriticalEmbedding.E n → M)
    let str := fun _ : CriticalEmbedding.E n ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
    let cov := fun i ↦ ordinaryReturnCovectors c u β actual (A i) (B₀ i) (a i) (b i)
    let first := fun (f : CriticalEmbedding.E n → StrongDual ℝ S) (i : Fin (L₀+1)) ↦
      if i = 0 then f else 0
    let power := (max 1 (2*freq))^J
    let factor := (2:ℝ)^J*(‖Complex.ofRealCLM‖*power + (2:ℝ)^J*power*‖Complex.I‖)
    let lift := registeredFineSlowLiftPrice j dim J cG G₀ Cχ freq Bβ B I
    let unit := ownerPairForceFee J factor ((2:ℝ)^J*lift)
    let extra := ownerPairNormalFee dim J B I (ownerPairForceFee J factor K)
    let price := unit*(u:ℝ)^2 * (∑ i, solution i*(h₀^(-η)*vals i)) + extra
    ForcingJet J δ O O R K → ForcingJet J δ O O T K →
    (∀ i : Fin (L₀+1), RegisteredSlotRepresentatives chart.stress (chart.metric c) site.σ
      ref chart.frame str ob Ω (χ i.val) (cov i) actual (first R i) (first T i) (U i) (V i)) →
    ForcingJet J δ O O ((∑ i, U i) ∘ (ob.symm : CriticalEmbedding.E n → M)) price ∧
    ForcingJet J δ O O ((∑ i, V i) ∘ (ob.symm : CriticalEmbedding.E n → M)) price := by
  intro ob active actual δ ref str cov first power factor lift unit extra price realJet imagJet reps
  obtain ⟨_,modelJet,phases⟩ := owner_harmonic_on_gates site rim φ wave o key ξ c d registered
    period k hp u pulse J hf
  have clock : (δ:ℝ) ≤ 2*(u:ℝ)^2 := by
    have edge := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ 4 by exact_mod_cast hi)
      (sq_nonneg (u:ℝ))
    change (d:ℝ)^2 ≤ _
    linarith only [pulse,edge]
  let weight := fun i ↦ solution i*(h₀^(-η)*vals i)
  let fee := fun i ↦ unit*(u:ℝ)^2*weight i + if i = 0 then extra else 0
  have all (i : Fin (L₀+1)) :
      ForcingJet J δ O O (U i ∘ (ob.symm : CriticalEmbedding.E n → M)) (fee i) ∧
      ForcingJet J δ O O (V i ∘ (ob.symm : CriticalEmbedding.E n → M)) (fee i) := by
    obtain ⟨same,phase⟩ := phases (χ i.val) ((held i).trans target) (covered i)
    have charges : ForcingJet J δ O O (first R i) (if i = 0 then K else 0) ∧
        ForcingJet J δ O O (first T i) (if i = 0 then K else 0) ∧
        ∀ z ∈ Ω, z ∉ tsupport (χ i.val) → first R i z = 0 ∧ first T i z = 0 := by
      by_cases initial : i = 0
      · subst i
        simpa only [first,if_true,Fin.val_zero] using And.intro realJet (And.intro imagJet off)
      · simp only [first,if_neg initial,Pi.zero_apply]
        exact ⟨ForcingJet.zero,ForcingJet.zero,fun _ _ _ ↦ ⟨by trivial,by trivial⟩⟩
    have rep : RegisteredSlotRepresentatives chart.stress met site.σ ref chart.frame str ob Ω
        (χ i.val) (cov i) actual (first R i) (first T i) (U i) (V i) := by
      rw [← metric]
      exact reps i
    have paid := registered_owner_profile_positions (site:=site) (o:=o) (J:=J)
      (h₀:=h₀) (η:=η) (u:=u) (mesh:=mesh) (width:=δ) met chart j c hc tensor metric
      geo target op inside sample dom room order fits narrow small fit bounded clock cg hg rows
      β ξ right hf (fun _ ↦ A i) (fun _ ↦ B₀ i) (fun _ ↦ a i) (fun _ ↦ b i) χ grade
      solution (fun _ ↦ vals i) i (high i) (cut i) (profiles i) actual (first R i) (first T i)
      (U i) (V i) charges.1 charges.2.1 charges.2.2 same (modelJet O) phase rep
    have cost : ownerPairForceFee J factor ((2:ℝ)^J*(lift*(u:ℝ)^2*(solution i*h₀^(-η)*vals i))) +
        ownerPairNormalFee dim J B I (ownerPairForceFee J factor (if i = 0 then K else 0)) = fee i :=
      owner_edge_fee dim J B I factor lift u (solution i) (h₀^(-η)) (vals i) K (i = 0)
    rw [← cost]
    exact paid
  exact ⟨owner_sum_positions op U (unit*(u:ℝ)^2) extra weight (fun i ↦ (all i).1),
    owner_sum_positions op V (unit*(u:ℝ)^2) extra weight (fun i ↦ (all i).2)⟩

#print axioms registered_owner_terminal_positions
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
