import CriticalEmbedding.Coefficients.RewrittenDetectorElection

/-! A chosen detector is strict on a compact positive pulse interval.
Its numerical window can therefore be intersected with the arithmetic,
metric and erasure windows. Restoring one global potential multiplies
the code on its own row by the square of that row's restoration factor. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.DetectorElection
  Incidence.JointDetector DenseFundedCharacters DenseRewrittenFunding Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {M E H P Site : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {q n m : ℕ}

/-- Detection on the prescribed interval, with a single list of
constant code vectors for its entire product with the manifold. -/
def DetectsOnPulse (I : ModelWithCorners ℝ E H) (F : Fin q → M → ℝ) (recv : Fin q → Fin 2)
    (pulse : Fin q) (amp : Fin q → M → ℝ) (code : Fin q → Fin m → ℝ) (lo hi : ℝ) : Prop :=
  ∀ x s, s ∈ Icc lo hi → ∀ w : Fin q → ℝ, w ≠ 0 →
    (∑ i, w i • intrinsicScalarSquare (I := I) (F i) x) = 0 →
    ∃ a : Fin 2, aggregate recv (pulseDiagonal pulse s) (fun i => amp i x) code w a ≠ 0

theorem DetectsScalarRows.on_interval {F : Fin q → M → ℝ} {recv : Fin q → Fin 2}
    {pulse : Fin q} {amp : Fin q → M → ℝ} {code : Fin q → Fin m → ℝ} {lo hi : ℝ} (hl : 0<lo)
    (hd : DetectsScalarRows I F recv pulse amp code) : DetectsOnPulse I F recv pulse amp code lo hi :=
  fun x s hs => hd x s (hl.trans_le hs.1)

theorem aggregate_scale_relation (recv : Fin q → Fin 2) (D amp : Fin q → ℝ) (code : Fin q → Fin m → ℝ)
    (w : Fin q → ℝ) (c : ℝ) (a : Fin 2) :
    aggregate recv D amp code (c • w) a = c • aggregate recv D amp code w a := by
  unfold aggregate
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : recv i = a <;> simp [h,smul_smul,div_eq_mul_inv,mul_assoc]

/-- Compactness applies to every true kernel direction of the varying
table and to the closed pulse interval simultaneously. -/
theorem compact_detector_window [CompactSpace M] [PseudoMetricSpace P]
    (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : P → Fin q → M → ℝ) (hF : ∀ i, AtlasFirstFamily A b (fun t => F t i))
    (recv : Fin q → Fin 2) (pulse : Fin q) (amp : Fin q → M → ℝ) (hamp : ∀ i, Continuous (amp i))
    (code : Fin q → Fin m → ℝ) (lo hi : ℝ) (hl : 0<lo) (t₀ : P)
    (seed : DetectsOnPulse I (F t₀) recv pulse amp code lo hi) :
    ∃ J : Set P, IsOpen J ∧ t₀ ∈ J ∧ ∀ t ∈ J, DetectsOnPulse I (F t) recv pulse amp code lo hi := by
  let K : Set ((M × ℝ) × (Fin q → ℝ)) := ((univ : Set M) ×ˢ Icc lo hi) ×ˢ Metric.sphere (0 : Fin q → ℝ) 1
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).prod (isCompact_sphere _ _)
  let raw (z : P × ((M × ℝ) × (Fin q → ℝ))) := (scalarAtlasTable A b (F z.1) z.2.1.1).mulVec z.2.2
  let out (a : Fin 2) (z : P × ((M × ℝ) × (Fin q → ℝ))) := aggregate recv (pulseDiagonal pulse (max lo z.2.1.2))
    (fun i => amp i z.2.1.1) code z.2.2 a
  have hraw : Continuous raw := by
    let π (z : P × ((M × ℝ) × (Fin q → ℝ))) := (z.1,z.2.1.1)
    have hπ : Continuous π := by dsimp [π]; fun_prop
    apply continuous_pi
    intro ab
    change Continuous (fun z : P × ((M × ℝ) × (Fin q → ℝ)) => ∑ i, (atlasScalarFirst A b (F z.1 i) z.2.1.1 ab.1 *
      atlasScalarFirst A b (F z.1 i) z.2.1.1 ab.2) * z.2.2 i)
    exact continuous_finsetSum _ (fun i _ => ((((hF i).2 ab.1).comp hπ).mul (((hF i).2 ab.2).comp hπ)).mul (by fun_prop))
  have hout (a : Fin 2) : Continuous (out a) := by
    apply continuous_pi
    intro j
    simp only [out,aggregate,Finset.sum_apply,apply_ite,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    apply continuous_finsetSum
    intro i _
    by_cases hh : recv i = a
    · simp only [if_pos hh]
      have hD : Continuous (fun z : P × ((M × ℝ) × (Fin q → ℝ)) => pulseDiagonal pulse (max lo z.2.1.2) i) := by
        by_cases hp : i = pulse <;> simp only [pulseDiagonal,hp,if_true,if_false] <;> fun_prop
      exact ((((show Continuous (fun z : P × ((M × ℝ) × (Fin q → ℝ)) => z.2.2 i) by fun_prop).mul ((hamp i).comp (by fun_prop))).div hD
        (fun z => (pulseDiagonal_pos pulse (hl.trans_le (le_max_left _ _)) i).ne')).mul continuous_const)
    · simp only [if_neg hh,Pi.zero_apply]
      exact continuous_const
  let O : Set (P × ((M × ℝ) × (Fin q → ℝ))) := {z | raw z ≠ 0} ∪ ⋃ a, {z | out a z ≠ 0}
  have hO : IsOpen O := (isOpen_ne_fun hraw continuous_const).union (isOpen_iUnion fun a => isOpen_ne_fun (hout a) continuous_const)
  have zero (t : P) (x : M) (s : ℝ) (w : Fin q → ℝ) : raw (t,((x,s),w)) = 0 ↔
      (∑ i, w i • intrinsicScalarSquare (I := I) (F t i) x) = 0 := by
    change w ∈ (scalarAtlasTable A b (F t) x).mulVecLin.ker ↔ _
    rw [scalarAtlasTable_kernel A b (F t) (fun i => (hF i).1 t) x,LinearMap.mem_ker,Fintype.linearCombination_apply]
  obtain ⟨δ,hδ,stable⟩ := compactChartParameterNeighborhood K hK (fun _ : Unit => O) (fun _ => hO) t₀ (by
    rintro _ ⟨⟨x,s⟩,w⟩ ⟨⟨_,hs⟩,hw⟩
    by_cases he : raw (t₀,((x,s),w)) = 0
    · have hne : w ≠ 0 := by
        intro h
        have hu := mem_sphere_zero_iff_norm.mp hw
        rw [h,norm_zero] at hu
        exact zero_ne_one hu
      obtain ⟨a,ha⟩ := seed x s hs w hne ((zero t₀ x s w).mp he)
      apply Or.inr
      refine mem_iUnion.mpr ⟨a,?_⟩
      change aggregate recv (pulseDiagonal pulse (max lo s)) (fun i => amp i x) code w a ≠ 0
      simpa only [max_eq_right hs.1] using ha
    · exact Or.inl he)
  refine ⟨Metric.ball t₀ δ,Metric.isOpen_ball,Metric.mem_ball_self hδ,?_⟩
  intro t ht x s hs w hn hz
  let u := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),norm_ne_zero_iff.mpr hn]
  have hsum : (∑ i, u i • intrinsicScalarSquare (I := I) (F t i) x) = 0 := by
    simp only [u,Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,hz,smul_zero]
  have he := stable () (show (t,((x,s),u)) ∈ Metric.closedBall t₀ δ ×ˢ K from
    ⟨Metric.ball_subset_closedBall ht,⟨mem_univ _,hs⟩,mem_sphere_zero_iff_norm.mpr hu⟩)
  rcases he with h | h
  · exact (h ((zero t x s u).mpr hsum)).elim
  · obtain ⟨a,ha⟩ := mem_iUnion.mp h
    refine ⟨a,fun hfail => ha ?_⟩
    change aggregate recv (pulseDiagonal pulse (max lo s)) _ code (‖w‖⁻¹ • w) a = 0
    rw [max_eq_right hs.1,aggregate_scale_relation,hfail,smul_zero]

/-- Restoration preserves the two actual outputs coefficient for
coefficient, including the pulse row. -/
theorem aggregate_restore (recv : Fin q → Fin 2) (D amp sc : Fin q → ℝ)
    (code : Fin q → Fin m → ℝ) (w : Fin q → ℝ) (a : Fin 2) :
    aggregate recv D amp (fun i => (sc i)^2 • code i) w a =
      aggregate recv D amp code (fun i => w i*(sc i)^2) a := by
  unfold aggregate
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : recv i = a
  · simp only [if_pos h,smul_smul]
    congr 1
    ring
  · simp [h]

theorem DetectsOnPulse.restore {F : Fin q → M → ℝ} (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i))
    {recv : Fin q → Fin 2} {pulse : Fin q} {amp : Fin q → M → ℝ} {code : Fin q → Fin m → ℝ} {lo hi : ℝ}
    (hd : DetectsOnPulse I F recv pulse amp code lo hi) (sc : Fin q → ℝ) (hn : ∀ i, sc i ≠ 0) :
    DetectsOnPulse I (fun i x => sc i * F i x) recv pulse amp (fun i => (sc i)^2 • code i) lo hi := by
  intro x s hs w hw hz
  let v (i) := w i*(sc i)^2
  have hv : v ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    intro h
    exact (mul_ne_zero hi (pow_ne_zero _ (hn i))) (congrFun h i)
  have hrel : (∑ i, v i • intrinsicScalarSquare (I := I) (F i) x) = 0 := by
    simpa only [v,intrinsicSquare_const_mul (I := I) (F _) (hf _) _ x,smul_smul] using hz
  obtain ⟨a,ha⟩ := hd x s hs v hv hrel
  exact ⟨a,by rwa [aggregate_restore]⟩

variable {I₀ U V Mark : Type*} [Fintype I₀] [Fintype U] [Fintype V] [Fintype Mark]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- The code assigned to one final integer candidate is fixed on each
physical name, independently of the point, pulse, and relation. -/
def restoredDetector {pos : 0<n} {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (name : Fin q ≃ FullPositions n pos I₀)
    (code : Fin q → Fin m → ℝ) (i : Fin q) : Fin m → ℝ :=
  (heldScalarScale (oldBatchScale z.oldScale₁ z.oldScale₂) (fun a => (z.masterScale a : ℝ)) (name i))^2 • code i

/-- The neighborhood in *all* the numerical rows, old shifts, and
master shifts on which an eventual integer candidate retains the
selected code after the exact restoration of its scalar potentials. -/
theorem integer_detector_window [CompactSpace M] (pos : 0<n)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l))
    (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (base : AllCoordinates n pos U V)
    (recv : Fin q → Fin 2) (pulse : Fin q) (amp : Fin q → M → ℝ) (hamp : ∀ i, Continuous (amp i))
    (code : Fin q → Fin m → ℝ) (lo hi : ℝ) (hl : 0<lo)
    (seed : DetectsScalarRows I (rewrittenList pos name raw ρ θ base) recv pulse amp code) :
    ∃ J : Set (AllCoordinates n pos U V), IsOpen J ∧ base ∈ J ∧
      ∀ (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (shift : MasterChoices n),
        ((z.normalized axis,z.normalizedShift),shift) ∈ J →
        DetectsOnPulse I (restoredScalarList pos axis z shift name ρ θ raw) recv pulse amp (restoredDetector z name code) lo hi := by
  let W := AllCoordinates n pos U V
  let atoms (i : Original n I₀ V U) := raw (.inl i)
  let G (i : PhysicalVertices n I₀) (v : W) := characterPhysicalFields v.1.1 atoms i
  have hG (i) : AtlasFirstFamily A b (G i) := numericalScalar_atlasFirstFamily A b
    (fun v : W => v.1.1) (continuous_fst.comp continuous_fst) atoms (fun j => hraw _) (channel i)
  let sh (v : W) := v.1.2
  have hc (j) : Continuous (fun v : W => sh v j) := (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  have fam := rewritten_family pos A b (fun v : W => v.2) continuous_snd sh hc G hG ρ
    (fun e => raw (.inr (.inl e))) θ (fun a j => raw (.inr (.inr (a,j)))) hρ (fun _ => hraw _) hθ (fun _ _ => hraw _)
  let F := rewrittenList pos name raw ρ θ
  obtain ⟨J,hJ,hbase,good⟩ := compact_detector_window A b F (fun i => fam (name i)) recv pulse amp hamp code lo hi hl base
    (seed.on_interval hl)
  refine ⟨J,hJ,hbase,?_⟩
  intro z shift hz
  let v : W := ((z.normalized axis,z.normalizedShift),shift)
  let s : OldLine n → ℝ := oldBatchScale (n := n) z.oldScale₁ z.oldScale₂
  let a (j : Fin 2) := (z.masterScale j : ℝ)
  let sc (i : Fin q) := heldScalarScale s a (name i)
  have hn (i : Fin q) : sc i ≠ 0 := by
    rcases h : name i with (x | (j | k)) | ⟨i₀,k⟩
    · simp [sc,h,heldScalarScale]
    · simpa [sc,h,heldScalarScale,s] using (oldBatchScale_pos z.oldPositive.1 z.oldPositive.2 j.val.1).ne'
    · simp [sc,h,heldScalarScale]
    · simpa [sc,h,heldScalarScale,a] using (z.masterPositive i₀).1.ne'
  have hshift : z.actualShift = fun j => s j.val.1 * z.normalizedShift j := funext z.restored
  have he : characterPhysicalFields (Iso := I₀) (z.integerRead axis) atoms = fun i x =>
      vertexScalarScale s a i * characterPhysicalFields v.1.1 atoms i x := funext (characterPhysicalFields_integer z axis atoms)
  have restore : restoredScalarList pos axis z shift name ρ θ raw = fun i x => sc i * F v i x := by
    funext i
    let assemble (shift' : PhysicalShift n pos) (fields : PhysicalVertices n I₀ → M → ℝ) : M → ℝ :=
      scalar (m := codeDimension (oldDegree n)) (layout shift) shift' fields ρ
        (fun e x => s e.val.1 * raw (.inr (.inl e)) x) θ
        (fun a₀ j x => a a₀ * raw (.inr (.inr (a₀,j))) x) (name i)
    have transfer := congrArg₂ assemble hshift he
    exact transfer.trans (rewrittenScalar_scaled (layout shift) z.normalizedShift (characterPhysicalFields v.1.1 atoms) ρ
      (fun j => raw (.inr (.inl j))) θ (fun a₀ j => raw (.inr (.inr (a₀,j)))) s a (name i))
  rw [restore]
  exact (good v hz).restore (fun i => (fam (name i)).1 v) sc hn

#print axioms compact_detector_window
#print axioms integer_detector_window

end CriticalEmbedding.Coefficients.FlagStarRows
