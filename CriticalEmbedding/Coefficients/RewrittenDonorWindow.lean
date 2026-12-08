import CriticalEmbedding.Coefficients.RewrittenSiteMasks
import CriticalEmbedding.Coefficients.PrescribedMetricIntegerTransfer

/-! Stability of the elected site selectors on the moving physical
kernel and restoration of these same selectors at an integer table. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Bundle Function Manifold Matrix Incidence Continuation
open scoped Classical Topology BigOperators ContDiff

variable {M E H Site P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] {q n : ℕ}

/-- Some fixed donor has full strength on an open neighborhood and
detects the actual normalized relation with this common margin. -/
def physicalDonorCover (F : Fin q → M → ℝ) (target : Site → Fin q) (d : Site → M → ℝ) (η : ℝ) : Prop :=
  ∀ (x : M) (w : Fin q → ℝ), (∀ i : Fin q, |w i| ≤ 1) → (∃ j : Fin q, |w j| = 1) →
    (∑ i, w i • intrinsicScalarSquare (I := I) (F i) x) = 0 →
    ∃ s, x ∈ interior {y | d s y = 1} ∧ η ≤ |w (target s)|

theorem physicalDonorCover_of_cores (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : Fin q → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i))
    (K : Site → Set M) (target : Site → Fin q) (d : Site → M → ℝ) (η : ℝ)
    (hd : ∀ s, K s ⊆ interior {y | d s y = 1}) :
    let held (x : M) (i : Fin q) : Bundle.Trivial M (EuclideanSpace ℝ (AtlasDirection A n × AtlasDirection A n)) x :=
      atlasSquareSection A b (F i) x
    (∀ x ∈ materialLoss held, ∃ s, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ materialLoss held ∩ U ⊆ K s) →
    (∀ s x, x ∈ K s → ∀ w, (x,w) ∈ normalizedHeldRelations held → η ≤ |w (target s)|) →
    physicalDonorCover (I := I) F target d η := by
  intro held cov floor x w hb hu hz
  have hw : (x,w) ∈ normalizedHeldRelations held := ⟨hb,hu,(atlasSquareSection_relation A b F hf x w).2 hz⟩
  have hx : x ∈ materialLoss held := ⟨(x,w),hw,rfl⟩
  obtain ⟨s,U,_,hxU,hK⟩ := cov x hx
  have h := hK ⟨hx,hxU⟩
  exact ⟨s,hd s h,floor s x h w hw⟩

/-- Compactness is applied to the entire normalized coefficient sphere,
so that a relation moving away from an old compact core is still seen
by an already installed donor. -/
theorem compactPhysicalDonorWindow [CompactSpace M] [PseudoMetricSpace P]
    (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : P → Fin q → M → ℝ) (hf : ∀ i, AtlasFirstFamily A b (fun z => F z i))
    (target : Site → Fin q) (d : Site → M → ℝ) (η : ℝ) (hη : 0 < η) (p₀ : P)
    (hseed : physicalDonorCover (I := I) (F p₀) target d η) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧
      ∀ p ∈ V, physicalDonorCover (I := I) (F p) target d (η/2) := by
  let X := M × (Fin q → ℝ)
  let box := Set.pi (univ : Set (Fin q)) (fun _ => Icc (-1:ℝ) 1)
  let face := ⋃ j : Fin q, {z : X | |z.2 j| = 1}
  let K : Set X := ((univ : Set M) ×ˢ box) ∩ face
  have hK : IsCompact K := (isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_Icc)).inter_right
    (isClosed_iUnion_of_finite fun j => isClosed_eq (((continuous_apply j).comp continuous_snd).abs) continuous_const)
  let val (z : P × X) := (scalarAtlasTable A b (F z.1) z.2.1).mulVec z.2.2
  have hv : Continuous val := by
    apply continuous_pi
    intro st
    change Continuous (fun z : P × X => ∑ i : Fin q,
      (atlasScalarFirst A b (F z.1 i) z.2.1 st.1 * atlasScalarFirst A b (F z.1 i) z.2.1 st.2) * z.2.2 i)
    have hp : Continuous (fun z : P × X => (z.1,z.2.1)) := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    exact continuous_finsetSum _ fun i _ => ((((hf i).2 st.1).comp hp).mul (((hf i).2 st.2).comp hp)).mul
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have zero (p : P) (x : M) (w : Fin q → ℝ) : val (p,(x,w)) = 0 ↔
      (∑ i, w i • intrinsicScalarSquare (I := I) (F p i) x) = 0 := by
    change w ∈ (scalarAtlasTable A b (F p) x).mulVecLin.ker ↔ _
    rw [scalarAtlasTable_kernel A b (F p) (fun i => (hf i).1 p) x,LinearMap.mem_ker,Fintype.linearCombination_apply]
  let U : Set (P × X) := {z | val z ≠ 0} ∪
    ⋃ s : Site, {z : P × X | z.2.1 ∈ interior {y | d s y = 1} ∧ η/2 < |z.2.2 (target s)|}
  have hU : IsOpen U := (isOpen_ne_fun hv continuous_const).union (isOpen_iUnion fun s =>
    (isOpen_interior.preimage (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt continuous_const (((continuous_apply (target s)).comp (continuous_snd.comp continuous_snd)).abs)))
  obtain ⟨δ,hδ,works⟩ := compactChartParameterNeighborhood K hK (fun _ : Unit => U) (fun _ => hU) p₀ (by
    rintro _ ⟨x,w⟩ ⟨⟨_,hb⟩,hu⟩
    by_cases hz : val (p₀,(x,w)) = 0
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (show (x,w) ∈ ⋃ j : Fin q, {z : X | |z.2 j| = 1} from hu)
      obtain ⟨s,hx,hs⟩ := hseed x w (fun i => abs_le.mpr (hb i (mem_univ _))) ⟨i,hi⟩ ((zero _ _ _).1 hz)
      exact Or.inr (mem_iUnion.mpr ⟨s,hx,(half_lt_self hη).trans_le hs⟩)
    · exact Or.inl hz)
  refine ⟨Metric.ball p₀ δ,Metric.isOpen_ball,Metric.mem_ball_self hδ,?_⟩
  intro p hp x w hb hu hz
  have hKx : (x,w) ∈ K := ⟨⟨mem_univ _,fun i _ => abs_le.mp (hb i)⟩,mem_iUnion.mpr hu⟩
  have h := works () (show (p,(x,w)) ∈ Metric.closedBall p₀ δ ×ˢ K from ⟨Metric.ball_subset_closedBall hp,hKx⟩)
  rcases h with h | h
  · exact (h ((zero _ _ _).2 hz)).elim
  · obtain ⟨s,hs⟩ := mem_iUnion.mp h
    exact ⟨s,hs.1,hs.2.le⟩

/-- A normalized relation of the restored squares gives a normalized
relation of the same pre-restoration table by multiplying its coordinates
by the individual squared restoration factors. The donor remains on
the same plateau. The ratio of the extreme factors gives a common floor. -/
theorem physicalDonorCover_scale (F : Fin q → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i))
    (target : Site → Fin q) (d : Site → M → ℝ) (η : ℝ) (hη : 0 < η)
    (h : physicalDonorCover (I := I) F target d η) (a : Fin q → ℝ) (ha : ∀ i, a i ≠ 0) :
    ∃ ζ : ℝ, 0 < ζ ∧ physicalDonorCover (I := I) (fun i y => a i * F i y) target d ζ := by
  by_cases hq : Nonempty (Fin q)
  · obtain ⟨j₀⟩ := hq
    obtain ⟨lo,_,hl⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin q)) (fun j => a j ^ 2)
      ⟨j₀,Finset.mem_univ _⟩
    obtain ⟨hi,_,hh⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q)) (fun j => a j ^ 2)
      ⟨j₀,Finset.mem_univ _⟩
    have pos (j : Fin q) : 0 < a j ^ 2 := sq_pos_of_ne_zero (ha j)
    refine ⟨η * a lo ^ 2 / a hi ^ 2,div_pos (mul_pos hη (pos _)) (pos _),?_⟩
    rintro x w hb ⟨j,hj⟩ hz
    let v (i : Fin q) := w i * a i ^ 2
    have hv : (∑ i, v i • intrinsicScalarSquare (I := I) (F i) x) = 0 := by
      have eq (j : Fin q) := intrinsicSquare_const_mul (I := I) (F j) (hf j) (a j) x
      simpa only [v,eq,smul_smul] using hz
    obtain ⟨k,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q)) (fun i => |v i|) ⟨j,Finset.mem_univ _⟩
    have hmax' : a lo ^ 2 ≤ |v k| := by
      calc
        a lo ^ 2 ≤ a j ^ 2 := hl j (Finset.mem_univ _)
        _ = |v j| := by simp [v,abs_mul,hj,abs_of_pos (pos j)]
        _ ≤ _ := hmax j (Finset.mem_univ _)
    have hk : 0 < |v k| := (pos lo).trans_le hmax'
    let u (i : Fin q) := |v k|⁻¹ * v i
    have hu (i : Fin q) : |u i| = |v i| / |v k| := by
      simp only [u,abs_mul,abs_of_pos (inv_pos.mpr hk),div_eq_inv_mul]
    have hsum : (∑ i, u i • intrinsicScalarSquare (I := I) (F i) x) = 0 := by
      simp only [u,mul_smul,← Finset.smul_sum,hv,smul_zero]
    obtain ⟨s,hs,hsu⟩ := h x u (fun i => by rw [hu,div_le_one hk]; exact hmax i (Finset.mem_univ _))
      ⟨k,by rw [hu,div_self hk.ne']⟩ hsum
    rw [hu,le_div_iff₀ hk] at hsu
    refine ⟨s,hs,(div_le_iff₀ (pos hi)).2 ?_⟩
    calc
      η * a lo ^ 2 ≤ η * |v k| := mul_le_mul_of_nonneg_left hmax' hη.le
      _ ≤ |v (target s)| := hsu
      _ = |w (target s)| * a (target s)^2 := by
        change |w (target s) * a (target s)^2|=_
        rw [abs_mul,abs_of_pos (pos _)]
      _ ≤ |w (target s)| * a hi ^ 2 := mul_le_mul_of_nonneg_left (hh _ (Finset.mem_univ _)) (abs_nonneg _)
  · exact ⟨1,by norm_num,fun _ _ _ ⟨j,_⟩ _ => (hq ⟨j⟩).elim⟩

namespace FlagStarRows

open DenseFundedCharacters DenseRewrittenFunding Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister

variable {I₀ U V Mark : Type*} [Fintype I₀] [Fintype U] [Fintype V] [Fintype Mark]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- Fix the two physical rewrite programs and the sites. Every integral
candidate in the numerical neighborhood has a common positive donor
floor for its restored global potential list. -/
theorem integer_donor_window [CompactSpace M] (pos : 0 < n)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (name : Fin q ≃ FullPositions n pos I₀) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (base : AllCoordinates n pos U V) (target : Site → Fin q) (d : Site → M → ℝ) (η : ℝ) (hη : 0 < η) :
    let F (v : AllCoordinates n pos U V) (i : Fin q) := scalar (layout v.2) v.1.2
      (characterPhysicalFields v.1.1 (fun j => raw (.inl j))) ρ (fun e => raw (.inr (.inl e))) θ
        (fun a j => raw (.inr (.inr (a,j)))) (name i)
    physicalDonorCover (I := I) (F base) target d η →
    ∃ J : Set (AllCoordinates n pos U V), IsOpen J ∧ base ∈ J ∧
      ∀ (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n),
        ((z.normalized axis,z.normalizedShift),m) ∈ J →
        ∃ ζ : ℝ, 0 < ζ ∧ physicalDonorCover (I := I) (restoredScalarList pos axis z m name ρ θ raw) target d ζ := by
  intro F hseed
  let W := AllCoordinates n pos U V
  let atoms (i : Original n I₀ V U) := raw (.inl i)
  let G (i : PhysicalVertices n I₀) (v : W) := characterPhysicalFields v.1.1 atoms i
  have hG (i) : AtlasFirstFamily A b (G i) := numericalScalar_atlasFirstFamily A b
    (fun v : W => v.1.1) (continuous_fst.comp continuous_fst) atoms (fun j => hraw _) (channel i)
  let sh (v : W) := v.1.2
  have hc (j) : Continuous (fun v : W => sh v j) := (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  have fam := rewritten_family pos A b (fun v : W => v.2) continuous_snd sh hc G hG ρ
    (fun e => raw (.inr (.inl e))) θ (fun a j => raw (.inr (.inr (a,j)))) hρ (fun _ => hraw _) hθ (fun _ _ => hraw _)
  obtain ⟨J,hJ,hbase,good⟩ := compactPhysicalDonorWindow A b F (fun i => fam (name i)) target d η hη base hseed
  refine ⟨J,hJ,hbase,?_⟩
  intro z m hz
  let v : W := ((z.normalized axis,z.normalizedShift),m)
  let s : OldLine n → ℝ := oldBatchScale (n := n) z.oldScale₁ z.oldScale₂
  let a (j : Fin 2) := (z.masterScale j : ℝ)
  let sc (i : Fin q) := heldScalarScale s a (name i)
  have hn (i : Fin q) : sc i ≠ 0 := by
    rcases h : name i with (x | (j | k)) | ⟨i₀,k⟩
    · simp [sc,h,heldScalarScale]
    · simpa [sc,h,heldScalarScale,s] using (oldBatchScale_pos z.oldPositive.1 z.oldPositive.2 j.val.1).ne'
    · simp [sc,h,heldScalarScale]
    · simpa [sc,h,heldScalarScale,a] using (z.masterPositive i₀).1.ne'
  have hshift : z.actualShift = fun j => s j.val.1*z.normalizedShift j := funext z.restored
  have he : characterPhysicalFields (Iso := I₀) (z.integerRead axis) atoms = fun i x =>
      vertexScalarScale s a i * characterPhysicalFields v.1.1 atoms i x :=
    funext (characterPhysicalFields_integer z axis atoms)
  have restore : restoredScalarList pos axis z m name ρ θ raw = fun i x => sc i * F v i x := by
    funext i
    let assemble (shift : PhysicalShift n pos) (fields : PhysicalVertices n I₀ → M → ℝ) : M → ℝ :=
      scalar (m := codeDimension (oldDegree n)) (layout m) shift fields ρ
        (fun e x => s e.val.1 * raw (.inr (.inl e)) x) θ
        (fun a₀ j x => a a₀ * raw (.inr (.inr (a₀,j))) x) (name i)
    have transfer := congrArg₂ assemble hshift he
    exact transfer.trans (rewrittenScalar_scaled (layout m) z.normalizedShift (characterPhysicalFields v.1.1 atoms) ρ
      (fun j => raw (.inr (.inl j))) θ (fun a₀ j => raw (.inr (.inr (a₀,j)))) s a (name i))
  rw [restore]
  exact physicalDonorCover_scale (F v) (fun i => (fam (name i)).1 v) target d (η/2) (half_pos hη) (good v hz) sc hn

#print axioms integer_donor_window

end FlagStarRows

end CriticalEmbedding.Coefficients
