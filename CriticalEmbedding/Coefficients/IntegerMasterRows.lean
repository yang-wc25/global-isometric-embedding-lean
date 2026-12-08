import CriticalEmbedding.Coefficients.RewrittenMasterRows
import CriticalEmbedding.Coefficients.IntegerDetectorWindow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-! Compact persistence of the full intrinsic master row table and its
exact integer restoration. Each receiving bank has its own integer
denominator. Its squared factor multiplies every public group Hessian
and is removed from the corresponding constant row code. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Bundle Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ U V M E H Mark W : Type*} [Fintype I₀] [Fintype U] [Fintype V] [Fintype Mark]
  {n q m k : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- The code multiplying the physical integer Hessians. It compensates
both the receiving scalar square and the two integer public covectors. -/
def restoredMasterCode {pos : 0<n} {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (name : Fin q ≃ FullPositions n pos I₀)
    (recv : Fin q → Fin 2) (code : Fin q → Fin m → ℝ) (i : Fin q) : Fin m → ℝ :=
  (((z.masterScale (recv i) : ℝ)^2)⁻¹) • restoredDetector z name code i

theorem aggregate_bank_scale (recv : Fin q → Fin 2) (D z : Fin q → ℝ) (code : Fin q → Fin m → ℝ)
    (c : Fin 2 → ℝ) (w : Fin q → ℝ) (a : Fin 2) :
    aggregate recv D z (fun i => c (recv i) • code i) w a = c a • aggregate recv D z code w a := by
  unfold aggregate
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : recv i = a
  · simp only [hi,if_true,smul_smul]
    rw [mul_comm]
  · simp [hi]

theorem restoredMasterCode_detects {pos : 0<n} {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (name : Fin q ≃ FullPositions n pos I₀)
    (F : Fin q → M → ℝ) (recv : Fin q → Fin 2) (pulse : Fin q) (amp : Fin q → M → ℝ)
    (code : Fin q → Fin m → ℝ) (lo hi : ℝ)
    (det : DetectsOnPulse I F recv pulse amp (restoredDetector z name code) lo hi) :
    DetectsOnPulse I F recv pulse amp (restoredMasterCode z name recv code) lo hi := by
  intro x s hs w hw hz
  obtain ⟨a,ha⟩ := det x s hs w hw hz
  refine ⟨a,?_⟩
  let factor (b : Fin 2) : ℝ := ((z.masterScale b : ℝ)^2)⁻¹
  change aggregate recv (pulseDiagonal pulse s) (fun i => amp i x)
    (fun i => factor (recv i) • restoredDetector z name code i) w a ≠ 0
  rw [aggregate_bank_scale recv (pulseDiagonal pulse s) (fun i => amp i x)
    (restoredDetector z name code) factor w a]
  exact smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (z.masterPositive a).1.ne'))) ha

theorem groupTensor_const_mul {X : Type*} [AddCommGroup X] [Module ℝ X]
    (α : Fin 2 → X →ₗ[ℝ] ℝ) (c u v : ℝ) :
    groupTensor (fun j => c • α j) u v = c^2 • groupTensor α u v := by
  ext p r
  simp only [groupTensor,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem intrinsicFirst_const_mul (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (s : ℝ) (x : M) :
    intrinsicScalarFirst (I := I) (fun y => s*f y) x = s • intrinsicScalarFirst (I := I) f x := by
  have potential : linearMaterialPotential (fun _ : Unit => s) (fun _ => f) = fun y => s * f y := by
    funext y
    simp [linearMaterialPotential,smul_eq_mul]
  rw [←potential]
  simpa only [linearMaterialFirst,Fintype.sum_unique] using
    linearMaterialPotential_first (I := I) (fun _ : Unit => s) (fun _ => f) (fun _ => hf) x

/-- Restore every individual tensor, not only its rank. The final code
has a bankwise inverse-square multiplier which is shared by every site
assigned to that bank. -/
theorem restore_master_row (pos : 0<n) (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (shift : MasterChoices n)
    (name : Fin q ≃ FullPositions n pos I₀) (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (recv : Fin q → Fin 2) (D amp : Fin q → ℝ) (δ : ℝ) (C : Matrix (Fin (count n)) (Fin m) ℝ)
    (V₀ : Fin q → Fin m → ℝ) (τ φ : Fin 2 → Fin (count n) → ℝ) (x : M) (i : Fin q) :
    let v : AllCoordinates n pos U V := ((z.normalized axis,z.normalizedShift),shift)
    let G := characterPhysicalFields (Iso := I₀) v.1.1 (fun j => raw (.inl j))
    let G' := characterPhysicalFields (Iso := I₀) (z.integerRead axis) (fun j => raw (.inl j))
    let s := oldBatchScale z.oldScale₁ z.oldScale₂
    let h (a : Fin 2) := (z.masterScale a : ℝ)
    intrinsicMasterRows (I := I) (restoredScalarList pos axis z shift name ρ θ raw)
      (fun a g j => G' (.inr (a,.inr (g,j)))) recv D amp δ C (restoredMasterCode z name recv V₀) τ φ x i =
    (heldScalarScale s h (name i))^2 • intrinsicMasterRows (I := I) (rewrittenList pos name raw ρ θ v)
      (fun a g j => G (.inr (a,.inr (g,j)))) recv D amp δ C V₀ τ φ x i := by
  intro v G G' s h
  let b := recv i
  let d := heldScalarScale s h (name i)
  let F := rewrittenList pos name raw ρ θ v
  let H (g : Fin (count n)) := groupTensor (fun j => intrinsicScalarFirst (I := I) (G (.inr (b,.inr (g,j)))) x) (τ b g) (φ b g)
  have cast (j : Fin 2) : h j ≠ 0 := Nat.cast_ne_zero.mpr (z.masterPositive j).1.ne'
  have hp (j : PhysicalVertices n I₀) : G' j = fun y => vertexScalarScale s h j * G j y := by
    funext y
    let atPoint (k : Original n I₀ V U) (_ : Unit) := raw (.inl k) y
    exact congrFun (characterPhysicalFields_integer z axis atPoint j) ()
  have hs : z.actualShift = fun j => s j.val.1*z.normalizedShift j := funext z.restored
  have F' : restoredScalarList pos axis z shift name ρ θ raw i = fun y => d*F i y := by
    let assemble (c : PhysicalShift n pos) (fields : PhysicalVertices n I₀ → M → ℝ) : M → ℝ :=
      scalar (m := codeDimension (oldDegree n)) (layout shift) c fields ρ
        (fun e y => s e.val.1 * raw (.inr (.inl e)) y) θ
        (fun a j y => h a * raw (.inr (.inr (a,j))) y) (name i)
    have transfer := congrArg₂ assemble hs (funext hp)
    exact transfer.trans (rewrittenScalar_scaled (layout shift) z.normalizedShift G ρ
      (fun e => raw (.inr (.inl e))) θ (fun a j => raw (.inr (.inr (a,j)))) s h (name i))
  have hG j : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G j) := linearMaterialPotential_smooth _ _ (fun _ => hraw _)
  have hScalar (j : FullPositions n pos I₀) : ContMDiff I 𝓘(ℝ,ℝ) ∞
      (scalar (layout shift) z.normalizedShift G ρ (fun e => raw (.inr (.inl e)))
        θ (fun a k => raw (.inr (.inr (a,k)))) j) := by
    rcases j with (l | (e | t)) | ⟨a,k⟩
    · exact hG _
    · have hc : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun _ : M => z.normalizedShift e) := contMDiff_const
      exact ((hG _).sub (hc.mul (hG _))).add ((hρ _).mul (hraw _))
    · exact hG _
    · exact (linearMaterialPotential_smooth _ _ (fun t => hG (.inr (a,t)))).add ((hθ _).mul (hraw _))
  have hFi : ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i) := hScalar (name i)
  have block (g : Fin (count n)) : groupTensor
      (fun j => intrinsicScalarFirst (I := I) (G' (.inr (b,.inr (g,j)))) x) (τ b g) (φ b g) = (h b)^2 • H g := by
    have each (j : Fin 2) : intrinsicScalarFirst (I := I) (G' (.inr (b,.inr (g,j)))) x =
        h b • intrinsicScalarFirst (I := I) (G (.inr (b,.inr (g,j)))) x := by
      rw [hp]
      exact intrinsicFirst_const_mul _ (hG _) _ x
    simp only [each]
    exact groupTensor_const_mul _ _ _ _
  unfold intrinsicMasterRows
  rw [F',intrinsicSquare_const_mul (F i) hFi]
  change D i • (d^2 • _) + (δ*amp i) • (∑ g, C.mulVec ((h b^2)⁻¹ • (d^2 • V₀ i)) g •
    groupTensor (fun j => intrinsicScalarFirst (I := I) (G' (.inr (b,.inr (g,j)))) x) (τ b g) (φ b g)) =
    d^2 • (D i • _ + (δ*amp i) • ∑ g, C.mulVec (V₀ i) g • H g)
  simp only [block,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,smul_add,Finset.smul_sum,smul_smul]
  congr 1
  · rw [mul_comm]
  · apply Finset.sum_congr rfl
    intro g _
    congr 1
    field_simp [cast b] <;> ring

/-- Both independent phase values of every public group have compact
representatives. Real.Angle.toReal takes its values in this interval. -/
abbrev GroupPhase (k : ℕ) := Fin 2 → Fin k → ↥(Icc (-Real.pi) Real.pi)

def phaseValue (u : GroupPhase k) (a : Fin 2) (g : Fin k) : ℝ := u a g

def circlePhase (u : Fin 2 → Fin k → Real.Angle) : GroupPhase k :=
  fun a g => ⟨(u a g).toReal,(u a g).neg_pi_lt_toReal.le,(u a g).toReal_le_pi⟩

/-- Matrix entries on the globally installed chart directions. Their
pairs detect an arbitrary material bilinear tensor at every point. -/
def atlasMasterEntry (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : Fin q → M → ℝ) (G : Fin 2 → Fin k → Fin 2 → M → ℝ) (recv : Fin q → Fin 2)
    (D amp : Fin q → ℝ) (δ : ℝ) (C : Matrix (Fin k) (Fin m) ℝ) (code : Fin q → Fin m → ℝ)
    (τ φ : Fin 2 → Fin k → ℝ) (x : M) (i : Fin q) (s t : AtlasDirection atlas n) :=
  D i * (atlasScalarFirst atlas b (F i) x s * atlasScalarFirst atlas b (F i) x t) +
    (δ*amp i) * ∑ g, C.mulVec (code i) g *
      ∑ j, ∑ l, primaryHessian (τ (recv i) g) (φ (recv i) g) j l *
        (atlasScalarFirst atlas b (G (recv i) g j) x s * atlasScalarFirst atlas b (G (recv i) g l) x t)

theorem atlasMasterEntry_eq (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : Fin q → M → ℝ) (G : Fin 2 → Fin k → Fin 2 → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i))
    (hg : ∀ a g j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G a g j)) (recv : Fin q → Fin 2) (D amp : Fin q → ℝ)
    (δ : ℝ) (C : Matrix (Fin k) (Fin m) ℝ) (code : Fin q → Fin m → ℝ) (τ φ : Fin 2 → Fin k → ℝ)
    (x : M) (i : Fin q) (s t : AtlasDirection atlas n) :
    atlasMasterEntry atlas b F G recv D amp δ C code τ φ x i s t =
      intrinsicMasterRows (I := I) F G recv D amp δ C code τ φ x i
        (atlasDirectionVector atlas b x s) (atlasDirectionVector atlas b x t) := by
  simp only [atlasMasterEntry,intrinsicMasterRows,intrinsicScalarSquare,groupTensor,LinearMap.add_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,smul_eq_mul,
    atlasScalarFirst_intrinsic atlas b _ (hf _),atlasScalarFirst_intrinsic atlas b _ (hg _ _ _)]
  rfl

/-- Full-rank openness uses all chart-direction pairs, including the
mixed terms. The compact marks comprise the entire material manifold,
the chosen closed pulse interval, and both phases in every group. -/
theorem compact_master_window [CompactSpace M] [PseudoMetricSpace W]
    (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (F : W → Fin q → M → ℝ)
    (G : W → Fin 2 → Fin k → Fin 2 → M → ℝ)
    (hf : ∀ i, AtlasFirstFamily atlas b (fun w => F w i))
    (hg : ∀ a g j, AtlasFirstFamily atlas b (fun w => G w a g j)) (recv : Fin q → Fin 2)
    (pulse : Fin q) (amp : Fin q → M → ℝ) (hamp : ∀ i, Continuous (amp i))
    (δ : ℝ) (C : Matrix (Fin k) (Fin m) ℝ) (code : Fin q → Fin m → ℝ) (lo hi : ℝ) (w₀ : W)
    (seed : ∀ x s, s ∈ Icc lo hi → ∀ τ φ : GroupPhase k, LinearIndependent ℝ (intrinsicMasterRows (I := I)
      (F w₀) (G w₀) recv (pulseDiagonal pulse s) (fun i => amp i x) δ C code (phaseValue τ) (phaseValue φ) x)) :
    ∃ J : Set W, IsOpen J ∧ w₀ ∈ J ∧ ∀ w ∈ J, ∀ x s, s ∈ Icc lo hi →
      ∀ τ φ : GroupPhase k, LinearIndependent ℝ (intrinsicMasterRows (I := I)
        (F w) (G w) recv (pulseDiagonal pulse s) (fun i => amp i x) δ C code (phaseValue τ) (phaseValue φ) x) := by
  let Marks := M × (↥(Icc lo hi) × (GroupPhase k × GroupPhase k))
  let pi (z : W × Marks) : W × M := (z.1,z.2.1)
  have hpi : Continuous pi := by dsimp only [pi,Marks]; fun_prop
  let mat (z : W × Marks) : Matrix (AtlasDirection atlas n × AtlasDirection atlas n) (Fin q) ℝ :=
    fun ab i => atlasMasterEntry atlas b (F z.1) (G z.1) recv (pulseDiagonal pulse z.2.2.1.val)
      (fun j => amp j z.2.1) δ C code (phaseValue z.2.2.2.1) (phaseValue z.2.2.2.2) z.2.1 i ab.1 ab.2
  have hmat : Continuous mat := by
    apply continuous_pi
    intro ab
    apply continuous_pi
    intro i
    have hD : Continuous (fun z : W × Marks => pulseDiagonal pulse z.2.2.1.val i) := by
      dsimp only [Marks]
      by_cases hp : i = pulse <;> simp only [pulseDiagonal,hp,ite_true,ite_false] <;> fun_prop
    have hA (j) (s) : Continuous (fun z : W × Marks => atlasScalarFirst atlas b (F z.1 j) z.2.1 s) :=
      ((hf j).2 s).comp hpi
    have hP (a g j s) : Continuous (fun z : W × Marks => atlasScalarFirst atlas b (G z.1 a g j) z.2.1 s) :=
      ((hg a g j).2 s).comp hpi
    have hangle (g) (j l : Fin 2) : Continuous (fun z : W × Marks => primaryHessian
        (phaseValue z.2.2.2.1 (recv i) g) (phaseValue z.2.2.2.2 (recv i) g) j l) := by
      dsimp only [Marks]
      by_cases he : j = l <;> by_cases h0 : j = 0 <;> simp only [primaryHessian,he,h0,ite_true,ite_false,phaseValue] <;> fun_prop
    change Continuous (fun z : W × Marks => _ + _)
    apply Continuous.add (hD.mul ((hA i ab.1).mul (hA i ab.2)))
    apply Continuous.mul (continuous_const.mul ((hamp i).comp (continuous_snd.comp hpi)))
    apply continuous_finsetSum
    intro g _
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro j _
    apply continuous_finsetSum
    intro l _
    exact (hangle g j l).mul ((hP _ g j ab.1).mul (hP _ g l ab.2))
  let Γ (z : W × Marks) := intrinsicMasterRows (I := I) (F z.1) (G z.1) recv (pulseDiagonal pulse z.2.2.1.val)
    (fun i => amp i z.2.1) δ C code (phaseValue z.2.2.2.1) (phaseValue z.2.2.2.2) z.2.1
  have eq (z : W × Marks) (w : Fin q → ℝ) : (mat z).mulVec w = 0 ↔ ∑ i, w i • Γ z i = 0 := by
    have entry (s t : AtlasDirection atlas n) : (mat z).mulVec w (s,t) =
        (∑ i, w i • Γ z i) (atlasDirectionVector atlas b z.2.1 s) (atlasDirectionVector atlas b z.2.1 t) := by
      simp only [Matrix.mulVec,dotProduct,mat,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [atlasMasterEntry_eq atlas b _ _ (fun i => (hf i).1 _) (fun a g j => (hg a g j).1 _),mul_comm]
    constructor
    · intro h
      exact atlasDirection_pair_ext atlas b z.2.1 _ (fun s t => (entry s t).symm.trans (congrFun h (s,t)))
    · intro h
      funext a
      exact (entry a.1 a.2).trans (by rw [h]; rfl)
  have faithful (z : W × Marks) : LinearIndependent ℝ (Γ z) ↔ q ≤ (mat z).rank := by
    have co : LinearIndependent ℝ (Γ z) ↔ LinearIndependent ℝ (mat z).col := by
      have cols (w : Fin q → ℝ) : ∑ i, w i • (mat z).col i = (mat z).mulVec w := by
        funext ab
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.col_apply]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      constructor
      · intro independent
        apply Fintype.linearIndependent_iff.mpr
        intro w hw
        exact Fintype.linearIndependent_iff.mp independent w ((eq z w).mp ((cols w).symm.trans hw))
      · intro independent
        apply Fintype.linearIndependent_iff.mpr
        intro w hw
        exact Fintype.linearIndependent_iff.mp independent w ((cols w).trans ((eq z w).mpr hw))
    rw [co,linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin]
    change q = Module.finrank ℝ (Submodule.span ℝ (range (mat z).col)) ↔ q ≤ (mat z).rank
    rw [← Matrix.rank_eq_finrank_span_cols]
    exact ⟨fun e => e.le,fun h => le_antisymm h (by simpa only [Fintype.card_fin] using (mat z).rank_le_card_width)⟩
  let O := {z : W × Marks | q ≤ (mat z).rank}
  obtain ⟨ε,hε,stable⟩ := compactChartParameterNeighborhood (univ : Set Marks) isCompact_univ (fun _ : Unit => O)
    (fun _ => openRealLowerRank mat hmat q) w₀ (fun _ s _ => (faithful (w₀,s)).mp
      (seed s.1 s.2.1.val s.2.1.property s.2.2.1 s.2.2.2))
  refine ⟨Metric.ball w₀ ε,Metric.isOpen_ball,Metric.mem_ball_self hε,?_⟩
  intro w hw x s hs τ φ
  let z : Marks := (x,⟨s,hs⟩,τ,φ)
  exact (faithful (w,z)).mpr (stable () ⟨Metric.ball_subset_closedBall hw,mem_univ z⟩)

/-- An open neighborhood of all real numerical parameters on which
every admissible integer candidate inherits full rank for the original
physical rows. Angles may be any circle elements, and may in particular
be the original integer characters of the slow torus variables. -/
theorem integer_master_window [CompactSpace M] (pos : 0<n) (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20))
    (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ) (atlas : FiniteJetAtlas I M)
    (b : Module.Basis (Fin n) ℝ E) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l))
    (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (base : AllCoordinates n pos U V)
    (recv : Fin q → Fin 2) (pulse : Fin q) (amp : Fin q → M → ℝ) (hamp : ∀ i, Continuous (amp i))
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin q → Fin (colors n) → ℝ) (δ lo hi : ℝ) :
    let F := rewrittenList pos name raw ρ θ base
    let G := characterPhysicalFields (Iso := I₀) base.1.1 (fun j => raw (.inl j))
    (∀ x s, s ∈ Icc lo hi → ∀ τ φ : GroupPhase (count n), LinearIndependent ℝ (intrinsicMasterRows (I := I)
      F (fun a g j => G (.inr (a,.inr (g,j)))) recv (pulseDiagonal pulse s) (fun i => amp i x) δ C code
      (phaseValue τ) (phaseValue φ) x)) →
    ∃ J : Set (AllCoordinates n pos U V), IsOpen J ∧ base ∈ J ∧
      ∀ (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (shift : MasterChoices n),
      ((z.normalized axis,z.normalizedShift),shift) ∈ J →
      let G' := characterPhysicalFields (Iso := I₀) (z.integerRead axis) (fun j => raw (.inl j))
      ∀ x s, s ∈ Icc lo hi → ∀ τ φ : Fin 2 → Fin (count n) → Real.Angle,
        LinearIndependent ℝ (intrinsicMasterRows (I := I) (restoredScalarList pos axis z shift name ρ θ raw)
          (fun a g j => G' (.inr (a,.inr (g,j)))) recv (pulseDiagonal pulse s) (fun i => amp i x) δ C
          (restoredMasterCode z name recv code) (fun a g => (τ a g).toReal) (fun a g => (φ a g).toReal) x) := by
  intro F G seed
  let W := AllCoordinates n pos U V
  let atoms (i : Original n I₀ V U) := raw (.inl i)
  let fields (i : PhysicalVertices n I₀) (v : W) := characterPhysicalFields v.1.1 atoms i
  have hG (i) : AtlasFirstFamily atlas b (fields i) := numericalScalar_atlasFirstFamily atlas b
    (fun v : W => v.1.1) (continuous_fst.comp continuous_fst) atoms (fun j => hraw _) (channel i)
  let sh (v : W) := v.1.2
  have hc (j) : Continuous (fun v : W => sh v j) := (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  let hF := rewritten_family pos atlas b (fun v : W => v.2) continuous_snd sh hc fields hG ρ
    (fun e => raw (.inr (.inl e))) θ (fun a j => raw (.inr (.inr (a,j)))) hρ (fun _ => hraw _) hθ (fun _ _ => hraw _)
  let pub (v : W) (a : Fin 2) (g : Fin (count n)) (j : Fin 2) := fields (.inr (a,.inr (g,j))) v
  obtain ⟨J,hJ,mem,keep⟩ := compact_master_window atlas b (rewrittenList pos name raw ρ θ) pub
    (fun i => hF (name i)) (fun a g j => hG (.inr (a,.inr (g,j)))) recv pulse amp hamp δ C code lo hi base seed
  refine ⟨J,hJ,mem,?_⟩
  intro z shift hz G' x s hs τ φ
  let v : W := ((z.normalized axis,z.normalizedShift),shift)
  let h a := (z.masterScale a : ℝ)
  let old : OldLine n → ℝ := oldBatchScale (n := n) z.oldScale₁ z.oldScale₂
  let d (i : Fin q) := heldScalarScale old h (name i)
  let Γ := intrinsicMasterRows (I := I) (rewrittenList pos name raw ρ θ v) (pub v) recv (pulseDiagonal pulse s)
    (fun i => amp i x) δ C code (phaseValue (circlePhase τ)) (phaseValue (circlePhase φ)) x
  have he := keep v hz x s hs (circlePhase τ) (circlePhase φ)
  have hn (i : Fin q) : d i ≠ 0 := by
    rcases eq : name i with (a | (j | k)) | ⟨a,k⟩
    · simp [d,eq,heldScalarScale]
    · simpa only [d,eq,heldScalarScale,old] using (oldBatchScale_pos z.oldPositive.1 z.oldPositive.2 j.val.1).ne'
    · simp [d,eq,heldScalarScale]
    · simpa only [d,eq,heldScalarScale,h] using (Nat.cast_ne_zero.mpr (z.masterPositive a).1.ne' : (z.masterScale a : ℝ) ≠ 0)
  have eq (i : Fin q) := restore_master_row pos axis z shift name raw hraw ρ θ hρ hθ recv (pulseDiagonal pulse s)
    (fun i => amp i x) δ C code (phaseValue (circlePhase τ)) (phaseValue (circlePhase φ)) x i
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  have hold : (∑ j, (w j*d j^2) • Γ j) = 0 := by
    change (∑ j, w j • intrinsicMasterRows (I := I) _ _ _ _ _ _ _ _
      (phaseValue (circlePhase τ)) (phaseValue (circlePhase φ)) x j) = 0 at hw
    simpa only [eq,smul_smul] using hw
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp he _ hold i)).resolve_right (pow_ne_zero 2 (hn i))

#print axioms restoredMasterCode_detects
#print axioms restore_master_row
#print axioms compact_master_window
#print axioms integer_master_window

end CriticalEmbedding.Coefficients.FlagStarRows
