import CriticalEmbedding.Feedback.HarmonicRotation

/-! Compose the full metric row price with the actual normal
frame. Use the physical source geometry at the working scale. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.PolarGap Installation.NativeAccelerationJets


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


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 2100000



open SignedPencils.P04
variable {h : ℕ}

def registeredCompFee (N : ℕ) (A B : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N+1), (i.factorial:ℝ)*|B| * |A| ^ i

theorem registered_comp_nn (N : ℕ) (A B : ℝ) : 0 ≤ registeredCompFee N A B :=
  Finset.sum_nonneg fun _ _ => by positivity

#print axioms registered_comp_nn

theorem registered_composition
    {«D» V W : Type*} [NormedAddCommGroup «D»] [NormedSpace ℝ «D»]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {v w : Pos} {O : Set «D»} {U : Set V} {z : «D»} {f : «D» → V} {g : V → W}
    {A B : ℝ} (opened : IsOpen O) (inside : z ∈ O) (op : IsOpen U) (point : f z ∈ U)
    (left : ContDiffOn ℝ ∞ f O) (right : ContDiffOn ℝ ∞ g U) (one : (w:ℝ) ≤ 1)
    (inner : ∀ j, 1 ≤ j → j ≤ N → ‖iteratedFDeriv ℝ j f z‖ ≤ (|A| * (w:ℝ)/(v:ℝ))^j)
    (outer : WeightedJetBound N w {f z} g B) :
    WeightedJetBound N v {z} (g ∘ f) (registeredCompFee N A B) := by
  have nearU : O ∩ f ⁻¹' U ∈ 𝓝 z := inter_mem (opened.mem_nhds inside)
    ((left.continuousOn.continuousAt (opened.mem_nhds inside)).preimage_mem_nhds (op.mem_nhds point))
  obtain ⟨P,sub,good,hit⟩ := _root_.mem_nhds_iff.mp nearU
  have maps : MapsTo f P U := fun _ hy => (sub hy).2
  refine ⟨registered_comp_nn _ _ _,?_⟩
  intro k hk y hy
  rw [mem_singleton_iff.mp hy]
  have reg : ContDiffOn ℝ (k : ℕ∞ω) f P :=
    (left.mono (fun _ h => (sub h).1)).of_le (by simp)
  have chain := norm_iteratedFDerivWithin_comp_le
    (right.of_le (by simp : (k : ℕ∞ω) ≤ ∞)) reg (n:=k) le_rfl
    op.uniqueDiffOn good.uniqueDiffOn maps hit
    (C:=|B| / (w:ℝ)^k) («D»:=|A| * (w:ℝ)/(v:ℝ))
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i op point]
      apply (le_div_iff₀ (pow_pos w.property k)).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one w.property.le one hi) (norm_nonneg _)).trans
        ((outer.2 i (hi.trans hk) _ (mem_singleton _)).trans (le_abs_self _)))
    (fun i hi hik => by
      rw [iteratedFDerivWithin_of_isOpen i good hit]
      exact inner i hi (hik.trans hk))
  rw [iteratedFDerivWithin_of_isOpen k good hit] at chain
  calc
    _ ≤ (v:ℝ)^k*((k.factorial:ℝ)*(|B| / (w:ℝ)^k)*(|A| * (w:ℝ)/(v:ℝ))^k) :=
      mul_le_mul_of_nonneg_left chain (pow_nonneg v.property.le _)
    _ = (k.factorial:ℝ)*|B| * |A| ^ k := by
      rw [div_pow,mul_pow]
      field_simp [v.property.ne',w.property.ne'] <;> ring
    _ ≤ _ := Finset.single_le_sum
      (f:=fun i : ℕ => (i.factorial:ℝ)*|B| * |A| ^ i)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : k < N+1))

theorem registered_right_inverse
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ p : S, p ≠ 0 → 0 < met p p)
    (row : X → S →L[ℝ] CriticalEmbedding.E h)
    {O : Set X} {z : X} (op : IsOpen O) (mem : z ∈ O)
    (regular : ContDiffOn ℝ ∞ row O) (onto : ∀ y ∈ O, Surjective (row y))
    {N J : ℕ} (grade : N ≤ J) {v : Pos} {B K : ℝ}
    (rows : WeightedJetBound N v {z} row B)
    (full : FullMetricRowJetPrice met J K (row z)) :
    ForcingJet N v O {z} (fun y => metricRowRightInverse met (row y))
      (registeredCompFee N (max 1 B) K) := by
  let U := {R : S →L[ℝ] CriticalEmbedding.E h | Surjective R}
  let g : (S →L[ℝ] CriticalEmbedding.E h) → CriticalEmbedding.E h →L[ℝ] S := metricRowRightInverse met
  have opened : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have right : ContDiffOn ℝ ∞ g U := fun R hr =>
    (metricRowRightInverse_smooth met positive R hr).contDiffWithinAt
  have composed := right.comp regular (show MapsTo row O U from fun x hx => onto x hx)
  have cap : 1 ≤ max 1 B := le_max_left _ _
  refine ⟨composed,composed.of_le (by simp),
    registered_composition (N:=N) (v:=v) (f:=row) (g:=g) (A:=max 1 B) (B:=K)
      (w:=⟨1,one_pos⟩) op mem opened full.1
      regular right le_rfl ?_ ?_⟩
  · intro i hi hik
    change ‖iteratedFDeriv ℝ i row z‖ ≤ (|max 1 B| * 1/(v:ℝ))^i
    rw [abs_of_nonneg (zero_le_one.trans cap),mul_one,div_pow]
    apply (le_div_iff₀ (pow_pos v.property i)).mpr
    rw [mul_comm]
    have power : max 1 B ≤ (max 1 B)^i := by simpa only [pow_one] using pow_le_pow_right₀ cap hi
    exact (rows.2 i hik z (mem_singleton _)).trans ((le_max_right _ _).trans power)
  · refine ⟨(norm_nonneg _).trans full.2.2.1,?_⟩
    intro i hi x hx
    rw [mem_singleton_iff.mp hx]
    change (1:ℝ)^i*‖iteratedFDeriv ℝ i g (row z)‖ ≤ K
    rw [one_pow,one_mul]
    exact full.2.2.2 i (hi.trans grade)

#print axioms registered_right_inverse

def registeredRiesz (h : ℕ) : StrongDual ℝ (CriticalEmbedding.E h) →L[ℝ] CriticalEmbedding.E h :=
  (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Restrict to a covered source ball. A positive row derivative recovers
one full ratio w/ell even when the geometry was bought at a larger scale. -/
theorem registered_slot_geometry {q N J : ℕ} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {G : X → Y} {μ : ℝ} {frame : X → CriticalEmbedding.E q →L[ℝ] Y}
    {strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q}
    {Ω Z O : Set X} {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    (geo : PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ N cG G₀ R₀ R_B F₀ E₀)
    (op : O ⊆ Ω) (sample : O ⊆ Z) (order : J ≤ N) (pos : 0 < ell) (w : Pos) :
    let p := (max 1 ((w:ℝ)/ell))^J
    PhysicalSourceRowGeometry j μ G frame strength O O w w J cG (p*|G₀|)
      (p*|R₀*Δ| / ell) |R_B| (p*|F₀|) (p*|E₀|) := by
  intro p
  have hn : 0 ≤ p := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have scale (k : ℕ) (hk : k ≤ J) : (w:ℝ)^k ≤ p * ell^k := by
    have bound : ((w:ℝ)/ell)^k ≤ p :=
      (pow_le_pow_left₀ (div_nonneg w.2.le pos.le) (le_max_right _ _) k).trans
        (pow_le_pow_right₀ (le_max_left _ _) hk)
    rw [div_pow] at bound
    exact (div_le_iff₀ (pow_pos pos _)).mp bound
  have pay (k : ℕ) (hk : k ≤ J) {r B : ℝ} (hr : 0 ≤ r) (bill : ell^k*r ≤ B) :
      (w:ℝ)^k*r ≤ p*|B| := by
    calc
      _ ≤ p*ell^k*r := mul_le_mul_of_nonneg_right (scale k hk) hr
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (bill.trans (le_abs_self _)) hn
  refine ⟨geo.smooth.mono op,fun x hx => geo.immersion x (op hx),fun x hx => geo.gram x (sample hx),
    fun k hk x hx => pay k hk (norm_nonneg _) (geo.position k (hk.trans order) x (sample hx)),
    geo.rowSmooth.mono op,fun x hx => geo.onto x (op hx),fun x hx => geo.reading x (op hx),
    fun x hx => geo.normal x (op hx),fun i => (geo.components i).mono op,?_,
    geo.frameSmooth.mono op,geo.strengthSmooth.mono op,
    fun x hx => (geo.inverse x (sample hx)).trans (le_abs_self _),?_⟩
  · intro k hk le x hx
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have old := geo.rows (l+1) hk (le.trans order) x (sample hx)
    rw [← Finset.mul_sum,pow_succ] at old ⊢
    have first := mul_le_mul_of_nonneg_right (scale l (by omega)) w.2.le
    refine (mul_le_mul_of_nonneg_right first (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).trans ?_
    have paid := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (old.trans (le_abs_self _)) hn) w.2.le
    apply le_of_mul_le_mul_right _ pos
    rw [mul_right_comm (p*|R₀*Δ| / ell) (w:ℝ) ell,div_mul_cancel₀ _ pos.ne']
    exact le_trans (le_of_eq (by ring)) paid
  · intro k hk x hx
    have old := geo.frameJets k (hk.trans order) x (sample hx)
    exact ⟨pay k hk (norm_nonneg _) old.1,pay k hk (norm_nonneg _) old.2⟩

#print axioms registered_slot_geometry

def registeredSlotStressFee (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ)
    (w : Pos) (cG G₀ L : ℝ) : ℝ :=
  let axis := EuclideanSpace.basisFun (Fin n) ℝ
  let dual := fun i ↦ InnerProductSpace.toDual ℝ X (axis i)
  let read := fun i ↦ (ContinuousLinearMap.apply ℝ ℝ (axis i) : StrongDual ℝ X →L[ℝ] ℝ)
  let slot := fun i ↦ ‖(EuclideanSpace.proj i : X →L[ℝ] ℝ)‖ * L
  let R := (2:ℝ)^N*G₀*slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
  let D₀ := ‖integerFeedbackStressRead j‖*((2:ℝ)^N*R*(G₀/(w:ℝ)))
  ∑ i, ((2:ℝ)^N*slot i*(D₀*‖axis i‖) + ∑ l, (2:ℝ)^N*(‖read l‖*(slot i/(w:ℝ)))*
    ‖mixedStressCovector j (dual l) (dual i)‖)

def registeredFineTangentPrice (J : ℕ) (cG G₀ : ℝ) : ℝ :=
  (2:ℝ)^J*G₀*slowInverseMajorant cG⁻¹ ((2:ℝ)^J*G₀^2) J

/-- The row and frame receipts apply on the same open cell. Read the
outer derivatives at the moving row, before composing with the row jets. -/
theorem registered_fine_position_normal
    {dim J ord : ℕ} {F : M → Y} {ob : OpenPartialHomeomorph M X} {σ : ℝ}
    (N₁ : NormalMeanChart S dim F ob σ) (met : S ≃L[ℝ] StrongDual ℝ S)
    {U₀ window : Set X} {δₚ : Pos} {τ B₁ invoice H : ℝ}
    (op : IsOpen U₀) (dom : U₀ ⊆ N₁.domain) (inside : U₀ ⊆ window)
    (fit : (δₚ:ℝ) ≤ 2*τ) (order : J ≤ ord)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (positive : ∀ p : S, p ≠ 0 → 0 < met p p)
    (force : X → StrongDual ℝ S) (jet : ForcingJet J δₚ U₀ U₀ force H) :
    ForcingJet J δₚ U₀ U₀
      (fun x => N₁.frame x (registeredRiesz dim (metricRowCoefficient met (N₁.row x) (force x))))
      ((2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*H*registeredCompFee J (max 1 B₁) invoice))) := by
  have data := rows.2 δₚ fit U₀ inside
  let R := fun x => metricRowRightInverse met (N₁.row x)
  have atPoint (z : X) (hz : z ∈ U₀) : ForcingJet J δₚ U₀ {z} R
      (registeredCompFee J (max 1 B₁) invoice) := by
    have row : WeightedJetBound J δₚ {z} N₁.row B₁ := by
      refine ⟨data.1.1,?_⟩
      intro k hk x hx
      rw [mem_singleton_iff.mp hx]
      exact data.1.2 k (hk.trans order) z hz
    exact registered_right_inverse met positive N₁.row op hz (N₁.rowSmooth.mono dom)
      (fun y hy => N₁.onto y (dom hy)) (order.trans (Nat.le_add_right _ 513))
      row (rows.1 z (inside hz))
  have sm : ContDiffOn ℝ ∞ R U₀ := fun z hz => (atPoint z hz).smooth z hz
  have inverse : ForcingJet J δₚ U₀ U₀ R (registeredCompFee J (max 1 B₁) invoice) :=
    ⟨sm,sm.of_le (by simp),registered_comp_nn _ _ _,
      fun k hk z hz => (atPoint z hz).budget.2.2 k hk z (mem_singleton _)⟩
  have frame : ForcingJet J δₚ U₀ U₀ N₁.frame 2 :=
    ⟨N₁.frameSmooth.mono dom,(N₁.frameSmooth.mono dom).of_le (by simp),data.2.2.1,
      fun k hk => data.2.2.2 k (hk.trans order)⟩
  have coeff := ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.compL ℝ (CriticalEmbedding.E dim) S ℝ)
    (ContinuousLinearMap.norm_compL_le ℝ (CriticalEmbedding.E dim) S ℝ) jet inverse
  exact ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim →L[ℝ] Y))
    ContinuousLinearMap.norm_id_le frame (ForcingJet.linear op Subset.rfl (registeredRiesz dim) coeff)

#print axioms registered_fine_position_normal

theorem registered_offset_scaled_injective (T : X →L[ℝ] Y) (inj : Injective T)
    (a : ℝ) (ha : a ≠ 0) : Injective (a • T : X →L[ℝ] Y) := by
  intro u v eq
  apply inj
  change a • T u = a • T v at eq
  simpa only [inv_smul_smul₀ ha] using congrArg (fun y : Y => a⁻¹ • y) eq

/-- The tangent lift compensates exactly for the scaling of the
reference map. The adjoint equation determines it on the tangent range. -/
theorem registered_offset_lift_scale (T : X →L[ℝ] Y) (inj : Injective T)
    (a : ℝ) (ha : a ≠ 0) (v : X) :
    a • freeGramRightInverse (a • T) v = freeGramRightInverse T v := by
  have span (L : X →L[ℝ] Y) : ∃ u : X, L u = freeGramRightInverse L v := by
    obtain ⟨u,eq⟩ := Installation.dualTangentLift_mem_range L ((InnerProductSpace.toDual ℝ X) v)
    change L u = freeGramRightInverse L
      ((InnerProductSpace.toDual ℝ X).symm ((InnerProductSpace.toDual ℝ X) v)) at eq
    rw [LinearIsometryEquiv.symm_apply_apply] at eq
    exact ⟨u,eq⟩
  have pair (L : X →L[ℝ] Y) (good : Injective L) (x : X) :
      inner ℝ (freeGramRightInverse L v) (L x) = inner ℝ v x := by
    have fixed : L.adjoint (freeGramRightInverse L v) = v :=
      DFunLike.congr_fun (freeGramRightInverse_spec L good) v
    rw [← L.adjoint_inner_left,fixed]
  let δ := a • freeGramRightInverse (a • T) v - freeGramRightInverse T v
  have orth (x : X) : inner ℝ δ (T x) = 0 := by
    unfold δ
    rw [inner_sub_left,real_inner_smul_left,← real_inner_smul_right,pair T inj]
    exact sub_eq_zero.mpr (pair (a • T) (registered_offset_scaled_injective T inj a ha) x)
  obtain ⟨u,hu⟩ := span (a • T)
  obtain ⟨w,hw⟩ := span T
  have range : T ((a*a) • u - w) = δ := by
    unfold δ
    rw [map_sub,map_smul,← smul_smul,← hu,← hw] <;> rfl
  have zero := orth ((a*a) • u - w)
  rw [range] at zero
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜:=ℝ)).mp zero)

#print axioms registered_offset_lift_scale

/-- The source prices are for the divided chart. The ordinary offset
uses the original chart. Their constant-direction connections coincide. -/
theorem registered_offset_connection_scale (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (F G : X → Y) (a : ℝ) (ha : a ≠ 0) (same : F = a • G)
    {O : Set X} (op : IsOpen O) (smooth : ContDiffOn ℝ ∞ G O)
    (imm : ∀ x ∈ O, Injective (fderiv ℝ G x)) (v : X) :
    EqOn (homogeneousStress j F (fun _ => v)) (homogeneousStress j G (fun _ => v)) O := by
  have dr : EqOn (fderiv ℝ F) (a • fderiv ℝ G) O := by
    intro x hx
    rw [same]
    exact (((smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.const_smul a).fderiv
  have reg : ContDiffOn ℝ ∞ (fderiv ℝ G) O := smooth.fderiv_of_isOpen op (by simp)
  intro x hx
  have first : fderiv ℝ F x = a • fderiv ℝ G x := dr hx
  have second : ShapeResponse.rawHessian F x = a • ShapeResponse.rawHessian G x :=
    (dr.eventuallyEq_of_mem (op.mem_nhds hx)).fderiv_eq.trans
      (((reg.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.const_smul a).fderiv
  have inj : Injective (fderiv ℝ F x) := by
    rw [first]
    exact registered_offset_scaled_injective _ (imm x hx) a ha
  have form : (registeredGramReader v (freeGramRightInverse (fderiv ℝ F x))).comp
        (ShapeResponse.rawHessian F x) =
      (registeredGramReader v (freeGramRightInverse (fderiv ℝ G x))).comp
        (ShapeResponse.rawHessian G x) := by
    rw [first,second]
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    change inner ℝ (freeGramRightInverse (a • fderiv ℝ G x) v)
      (a • ShapeResponse.rawHessian G x u w) =
        inner ℝ (freeGramRightInverse (fderiv ℝ G x) v) (ShapeResponse.rawHessian G x u w)
    rw [real_inner_smul_right,← real_inner_smul_left,registered_offset_lift_scale _ (imm x hx) a ha]
  rw [registered_connection_read j F x v inj,registered_connection_read j G x v (imm x hx),form]

#print axioms registered_offset_connection_scale

#print axioms registered_composition
#print axioms registered_offset_scaled_injective

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
