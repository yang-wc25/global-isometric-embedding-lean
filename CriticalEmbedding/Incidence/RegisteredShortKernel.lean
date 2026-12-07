import CriticalEmbedding.Incidence.FundedBaselineFaithful
import CriticalEmbedding.Coefficients.SparseComplementLoss
import CriticalEmbedding.Coefficients.JointFirstRank

/-!
# The short first kernel on actual registered elementary columns

The same elected numerical readings of the three physical registers are
used for every short list. A loss of two columns is eliminated on
material points, and a union of the column supports of two rank-two
formal matrices is short by the principal-pivot bound. An enabled pure
bank uses the full rank of its own basic register.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.RegisteredShort

open Matrix Set MeasureTheory Manifold OldClassification BaselineBlocks CriticalEmbedding.Coefficients
  CriticalEmbedding.Coefficients.Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n p v Δ k : ℕ} {I : Type*} [Fintype I]

/-- Actual nonzero columns, with the original named vertex type. -/
def columns (D : Matrix I I ℝ) : Finset I := Finset.univ.filter (fun j => D.col j ≠ 0)

@[simp] theorem mem_columns (D : Matrix I I ℝ) (j : I) : j ∈ columns D ↔ ∃ i, D i j ≠ 0 := by
  constructor
  · intro hj
    by_contra! hz
    exact (Finset.mem_filter.mp hj).2 (funext hz)
  · rintro ⟨i,hi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => hi (congrFun h i)⟩

theorem coe_columns (D : Matrix I I ℝ) : (columns D : Set I) = columnSet D := by
  ext i
  exact mem_columns _ _

/-- Transport the principal-pivot sparse column count to the actual named
vertex type. Equality of the column finsets is proved before taking card. -/
theorem columns_card (D : Matrix I I ℝ) (hD : D.IsSymm) (stars : I → Finset I)
    (hs : ∀ j l, l ∉ stars j → D j l = 0) (hΔ : ∀ j, (stars j).card ≤ Δ+1) :
    (columns D).card ≤ D.rank*(Δ+1) := by
  classical
  let e := (Fintype.equivFin I).symm
  let D' := D.submatrix e e
  let S' (i : Fin (Fintype.card I)) := (stars (e i)).map e.symm.toEmbedding
  have hsym : D'.IsSymm := hD.submatrix e
  have hz (i j) (hn : j ∉ S' i) : D' i j = 0 := by
    apply hs
    exact fun h => hn (Finset.mem_map.mpr ⟨e j,h,e.symm_apply_apply _⟩)
  have hsize (i) : (S' i).card ≤ Δ+1 := by simpa [S'] using hΔ (e i)
  have bound := Phase1Check.nonzeroColumnCardBound D' hsym S' hz hsize
  have heq : (Phase1Check.nonzeroColumns D').map e.toEmbedding = columns D := by
    ext j
    rw [mem_columns]
    constructor
    · rintro hj
      obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hj
      have hn := (Finset.mem_filter.mp hl).2
      by_contra! hh
      apply hn
      funext a
      exact hh (e a)
    · rintro ⟨i,hi⟩
      refine Finset.mem_map.mpr ⟨e.symm j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply _⟩
      intro h
      have hh := congrFun h (e.symm i)
      change D (e (e.symm i)) (e (e.symm j)) = 0 at hh
      exact hi (by simpa using hh)
  rw [← heq,Finset.card_map]
  exact bound.trans (Nat.mul_le_mul_right _ (D.rank_submatrix_le e e))

/-- Restriction to the real columns injects the supported first kernel
into the kernel of the corresponding rectangular material array. -/
theorem supported_kernel_dim (P : Matrix (Fin n) I ℝ) (S : Finset I) :
    Module.finrank ℝ (Funded.supportedFirstKernel P (S : Set I)) +
      (P.submatrix id (Subtype.val : S → I)).rank ≤ S.card := by
  classical
  let F := P.submatrix id (Subtype.val : S → I)
  let K := Funded.supportedFirstKernel P (S : Set I)
  let take : (I → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.pi (fun j => LinearMap.proj j.val)
  have null (u : K) : take u.val ∈ F.mulVecLin.ker := by
    apply LinearMap.mem_ker.mpr
    funext a
    let f := fun j => P a j * u.val j
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ S) f
    have hc : (∑ i : {j : I // j ∉ S}, f i.val) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [f,u.property.2 i.val i.property]
    have htot : (∑ j, f j) = 0 := congrFun u.property.1 a
    rw [hc,add_zero,htot] at hsplit
    change (∑ j : S, f j.val) = 0
    let total (inst : Fintype S) : ℝ :=
      (@Finset.univ S inst).sum (fun j => f j.val)
    have same (a b : Fintype S) : total a = total b := congrArg total (Subsingleton.elim a b)
    exact (same _ _).trans hsplit
  let lift : K →ₗ[ℝ] F.mulVecLin.ker := (take.comp K.subtype).codRestrict _ null
  have hinj : Function.Injective lift := by
    intro u w h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · exact congrFun (congrArg Subtype.val h) ⟨i,hi⟩
    · rw [u.property.2 i hi,w.property.2 i hi]
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  have hsum := F.mulVecLin.finrank_range_add_finrank_ker
  change F.rank + Module.finrank ℝ F.mulVecLin.ker = Module.finrank ℝ (S → ℝ) at hsum
  have hcard : Module.finrank ℝ (S → ℝ) = S.card := by simp
  change Module.finrank ℝ K + F.rank ≤ S.card
  rw [hcard] at hsum
  omega

/-- After the rank-loss-two election for sublists of length 4(Δ+1), any
two symmetric formal nulls of rank at most two have one common short
first kernel. The support is the true column support on both sides. -/
theorem pair_kernel_dim (P : Matrix (Fin n) I ℝ) (D E : Matrix I I ℝ) (hD : D.IsSymm) (hE : E.IsSymm)
    (hrD : D.rank ≤ 2) (hrE : E.rank ≤ 2) (stars : I → Finset I) (hΔ : ∀ i, (stars i).card ≤ Δ+1)
    (hsD : ∀ i j, j ∉ stars i → D i j = 0) (hsE : ∀ i j, j ∉ stars i → E i j = 0)
    (hshort : ∀ S : Finset I, S.card ≤ 4*(Δ+1) → S.card ≤ (P.submatrix id (Subtype.val : S → I)).rank+1) :
    Module.finrank ℝ (Funded.supportedFirstKernel P (columnSet D ∪ columnSet E)) ≤ 1 := by
  let S := columns D ∪ columns E
  have hcard : S.card ≤ 4*(Δ+1) := by
    have h₁ := (columns_card D hD stars hsD hΔ).trans (Nat.mul_le_mul_right (Δ+1) hrD)
    have h₂ := (columns_card E hE stars hsE hΔ).trans (Nat.mul_le_mul_right (Δ+1) hrE)
    exact (Finset.card_union_le _ _).trans (by omega)
  have h := supported_kernel_dim P S
  have hr := hshort S hcard
  have he : (S : Set I) = columnSet D ∪ columnSet E := by simp [S,coe_columns]
  rw [← he]
  omega

/-- On an enabled bank, true full rank of the basic register and full row
rank of the selected numerical readings are sufficient for independence
of the corresponding actual material firsts. -/
theorem enabled_bank_columns {R J : Type*} [Fintype R] [Fintype J]
    (base : Matrix (Fin n) R ℝ) (W : Matrix J R ℝ)
    (hbase : base.rank = Fintype.card R) (hW : W.rank = Fintype.card J) :
    LinearIndependent ℝ (base*W.transpose).col := by
  have hb : Function.Injective base.mulVec := Matrix.mulVec_injective_iff.mpr <|
    linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank,← Matrix.rank_eq_finrank_span_cols,hbase])
  have hw : Function.Injective W.transpose.mulVec := Matrix.mulVec_injective_iff.mpr <|
    linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank,← Matrix.rank_eq_finrank_span_cols,Matrix.rank_transpose,hW])
  apply Matrix.mulVec_injective_iff.mp
  intro x y h
  apply hw
  apply hb
  simpa only [Matrix.mulVec_mulVec] using h

section Registered

variable {O A B L R U J : Type*} [Fintype O] [Fintype A] [Fintype B]
  [Fintype L] [Fintype R] [Fintype U] [Fintype J]

/-- The exact small-register minor condition produced by the one numerical
election, reusable unchanged in the sparse congruence tests. -/
def SmallRegisterRanks (K : ℕ) (w : RegisterCells O U A L B R → ℝ) : Prop :=
  ∀ S : Finset (RegisteredNames O A B J), S.card ≤ K →
    (Matrix.of (fun (i : {j : O // Sum.inl j ∈ S}) u => w (.inl (i.val,u)))).rank =
      Fintype.card {j : O // Sum.inl j ∈ S} ∧
    (Matrix.of (fun (i : {j : A // Sum.inr (Sum.inl j) ∈ S}) u => w (.inr (.inl (i.val,u))))).rank =
      Fintype.card {j : A // Sum.inr (Sum.inl j) ∈ S} ∧
    (Matrix.of (fun (i : {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S}) u => w (.inr (.inr (i.val,u))))).rank =
      Fintype.card {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S}

def selectedRead (w : RegisterCells O U A L B R → ℝ) (oL : Matrix O L ℝ) (oR : Matrix O R ℝ)
    (e : Fin v ≃ RegisteredNames O A B J) {s : ℕ} (f : Fin s ↪ Fin v) :
    (RegisteredInputs L R U J → Fin n → ℝ) →L[ℝ] RectBlock n s :=
  (selectedComplementColumns f).comp ((registeredMaterialOrder e).comp (registeredSampleMap n oL oR
    (fun i u => w (.inl (i,u))) (fun i l => w (.inr (.inl (i,l)))) (fun i r => w (.inr (.inr (i,r))))))

theorem selectedRead_surjective {K s : ℕ} (w : RegisterCells O U A L B R → ℝ)
    (hw : SmallRegisterRanks (J := J) K w) (oL : Matrix O L ℝ) (oR : Matrix O R ℝ)
    (e : Fin v ≃ RegisteredNames O A B J) (f : Fin s ↪ Fin v) (hs : s ≤ K) :
    Function.Surjective (selectedRead (n := n) w oL oR e f) := by
  classical
  intro H
  let labels := f.trans e.toEmbedding
  let S := Finset.univ.map labels
  have hcard : S.card ≤ K := by simpa [S] using hs
  obtain ⟨ho,hl,hr⟩ := hw S hcard
  let Z := Function.extend labels (fun j => fun a => H a j) (fun _ => 0)
  obtain ⟨α,ha⟩ := registerSynthesis_freeOn oL oR (fun i u => w (.inl (i,u)))
    (fun i l => w (.inr (.inl (i,l)))) (fun i r => w (.inr (.inr (i,r)))) S ho hl hr Z
  refine ⟨α,?_⟩
  funext a j
  let old : Matrix O U ℝ := fun i u => w (.inl (i,u))
  let left : Matrix A L ℝ := fun i l => w (.inr (.inl (i,l)))
  let right : Matrix B R ℝ := fun i r => w (.inr (.inr (i,r)))
  change registeredSampleMap n oL oR old left right α (labels j) a = H a j
  have read := congrFun (congrFun (registeredSampleMap_apply oL oR old left right α) (labels j)) a
  have hj : labels j ∈ S := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  exact read.trans ((congrFun (ha (labels j) hj) a).trans (congrFun (labels.injective.extend_apply _ _ j) a))

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I₀ : ModelWithCorners ℝ E H} [I₀.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I₀ ∞ M] [Fintype N]

/-- Rank at most s−2 is absent outside a parameter null set on an entire
material chart. Both the smoothness and the needed surjectivity come from
the actual registered affine scalar field; they need no transversality
hypothesis at this stage. -/
theorem selected_loss_two_null {K s : ℕ} (w : RegisterCells O U A L B R → ℝ)
    (hw : SmallRegisterRanks (J := J) K w) (oL : Matrix O L ℝ) (oR : Matrix O R ℝ)
    (e : Fin v ≃ RegisteredNames O A B J) (f : Fin s ↪ Fin v) (hs : s ≤ K) (h₂ : 2 ≤ s) (hsize : 2*K ≤ n)
    (atlas : FiniteJetAtlas I₀ M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) (c : M) :
    let P := affineRegisteredPlaneTable atlas coords f₀ b names (Equiv.refl (Fin n)).toEmbedding c e oL oR w
    volume {u : Fin p → ℝ | ∃ y ∈ (extChartAt I₀ c).target,
      (Matrix.of (selectedComplementColumns f (P (u,y)))).rank ≤ s-2} = 0 := by
  let plane := (Equiv.refl (Fin n)).toEmbedding
  let raw := affineRestrictedElementaryReadings atlas f₀ b names plane c
  let read := selectedRead (n := n) w oL oR e f
  let U₀ := (extChartAt I₀ c).target
  let P := affineRegisteredPlaneTable atlas coords f₀ b names plane c e oL oR w
  let F := fun z : (Fin p → ℝ) × E => read (raw (coords z.1,z.2))
  have he := isOpen_extChartAt_target (I := I₀) c
  have hraw := affineRestrictedElementaryReadings_regular atlas f₀ hf b names plane c
  let π := fun z : (Fin p → ℝ) × E => (coords z.1,z.2)
  have hπ : ContDiff ℝ ∞ π := (coords.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ U₀) := read.contDiff.comp_contDiffOn
    (hraw.1.comp hπ.contDiffOn (fun _ hz => ⟨mem_univ _,hz.2⟩))
  have fee : Module.finrank ℝ E < (n-(s-2))*(s-(s-2)) := by
    rw [show s-(s-2) = 2 by omega]
    have hdim : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
    omega
  change volume {u : Fin p → ℝ | ∃ y ∈ U₀, (Matrix.of (F (u,y))).rank ≤ s-2} = 0
  apply jointFirstRankProjectionNull U₀ he F hF _ fee
  intro u y hy
  have hd := (hraw.1.contDiffAt ((isOpen_univ.prod he).mem_nhds
    (show (coords u,y) ∈ univ ×ˢ U₀ from ⟨mem_univ _,hy⟩))).differentiableAt (by simp)
  have hslice : DifferentiableAt ℝ (fun q => raw (q,y)) (coords u) :=
    DifferentiableAt.comp (g := raw) (f := fun q => (q,y)) (coords u) hd
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (coords u) y).differentiableAt
  have hchain := ((read.hasFDerivAt.comp (coords u) hslice.hasFDerivAt).comp u coords.toContinuousLinearMap.hasFDerivAt).fderiv
  change Function.Surjective (fderiv ℝ (((fun t => read t) ∘ fun q => raw (q,y)) ∘ fun t => coords t) u)
  rw [hchain]
  exact (selectedRead_surjective w hw oL oR e f hs).comp ((hraw.2 (coords u) y hy).comp coords.surjective)

/-- The numerics are held fixed across the entire finite list of material
column subsets. Every retained subset loses at most one rank, everywhere
on the chart, for a common conull set of original affine parameters. -/
theorem ae_short_column_ranks {K : ℕ} (w : RegisterCells O U A L B R → ℝ)
    (hw : SmallRegisterRanks (J := J) K w) (oL : Matrix O L ℝ) (oR : Matrix O R ℝ)
    (e : Fin v ≃ RegisteredNames O A B J) (hsize : 2*K ≤ n)
    (atlas : FiniteJetAtlas I₀ M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) (c : M) :
    let P := affineRegisteredPlaneTable atlas coords f₀ b names (Equiv.refl (Fin n)).toEmbedding c e oL oR w
    ∀ᵐ u ∂(volume : Measure (Fin p → ℝ)), ∀ y ∈ (extChartAt I₀ c).target, ∀ S : Finset (Fin v), S.card ≤ K →
      S.card ≤ ((Matrix.of (P (u,y))).submatrix id (Subtype.val : S → Fin v)).rank+1 := by
  classical
  intro P
  let Test := {S : Finset (Fin v) // 2 ≤ S.card ∧ S.card ≤ K}
  let order (h : Test) : Fin h.val.card ≃ h.val := Fintype.equivOfCardEq (by simp)
  let select (h : Test) := (order h).toEmbedding.trans (Function.Embedding.subtype _)
  let bad (h : Test) := {u : Fin p → ℝ | ∃ y ∈ (extChartAt I₀ c).target,
    (Matrix.of (selectedComplementColumns (select h) (P (u,y)))).rank ≤ h.val.card-2}
  have hz (h : Test) : volume (bad h) = 0 :=
    selected_loss_two_null w hw oL oR e (select h) h.property.2 h.property.1 hsize atlas coords f₀ hf b names c
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hz)] with u hu
  intro y hy S hK
  by_cases low : S.card < 2
  · omega
  let h : Test := ⟨S,by omega,hK⟩
  let T := (Matrix.of (P (u,y))).submatrix id (Subtype.val : S → Fin v)
  have hr : (Matrix.of (selectedComplementColumns (select h) (P (u,y)))).rank = T.rank :=
    T.rank_submatrix (Equiv.refl (Fin n)) (order h)
  have hn : ¬ (Matrix.of (selectedComplementColumns (select h) (P (u,y)))).rank ≤ S.card-2 :=
    fun hh => hu (mem_iUnion.mpr ⟨h,y,hy,hh⟩)
  change S.card ≤ T.rank+1
  omega

/-- This is the geometric two-null uniqueness test for any actual sparse
layout in the chosen material frame. The stars and the two formal matrices
can be chosen after the raw scalar fields and material point. -/
theorem ae_registered_pair_kernel {K : ℕ} (w : RegisterCells O U A L B R → ℝ)
    (hw : SmallRegisterRanks (J := J) K w) (oL : Matrix O L ℝ) (oR : Matrix O R ℝ)
    (e : Fin v ≃ RegisteredNames O A B J) (hsize : 2*K ≤ n)
    (atlas : FiniteJetAtlas I₀ M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) (c : M) :
    let P := affineRegisteredPlaneTable atlas coords f₀ b names (Equiv.refl (Fin n)).toEmbedding c e oL oR w
    ∀ᵐ u ∂(volume : Measure (Fin p → ℝ)), ∀ y ∈ (extChartAt I₀ c).target, ∀ Δ : ℕ, 4*(Δ+1) ≤ K →
      ∀ stars : Fin v → Finset (Fin v), (∀ i, (stars i).card ≤ Δ+1) →
      ∀ D F : Matrix (Fin v) (Fin v) ℝ, D.IsSymm → F.IsSymm → D.rank ≤ 2 → F.rank ≤ 2 →
      (∀ i j, j ∉ stars i → D i j = 0) → (∀ i j, j ∉ stars i → F i j = 0) →
      Module.finrank ℝ (Funded.supportedFirstKernel (Matrix.of (P (u,y))) (columnSet D ∪ columnSet F)) ≤ 1 := by
  intro P
  filter_upwards [ae_short_column_ranks w hw oL oR e hsize atlas coords f₀ hf b names c] with u hu
  intro y hy Δ hK star hdegree D F hD hF hrD hrF hsD hsF
  exact pair_kernel_dim _ D F hD hF hrD hrF star hdegree hsD hsF (fun S hS => hu y hy S (hS.trans hK))

/-- Both master arrays read the *same* underlying registered jet as the
old numerical rows. A full-rank material register makes all selected formal
master coordinates independent when their numerical rows have full rank. -/
theorem true_bank_columns {d : ℕ} (w : RegisterCells O U A L B R → ℝ) (oL : Matrix O L ℝ) (oR : Matrix O R ℝ)
    (α : RegisteredInputs L R U J → Fin d → ℝ) (S₁ : Finset A) (S₂ : Finset B) :
    let W₁ := Matrix.of fun (i : S₁) (l : L) => w (.inr (.inl (i.val,l)))
    let W₂ := Matrix.of fun (i : S₂) (r : R) => w (.inr (.inr (i.val,r)))
    let A₁ := Matrix.of fun a (l : L) => α (.inl l) a
    let A₂ := Matrix.of fun a (r : R) => α (.inr (.inl r)) a
    let table := registerSynthesis oL oR (fun i u => w (.inl (i,u))) (fun i l => w (.inr (.inl (i,l))))
      (fun i r => w (.inr (.inr (i,r)))) α
    (W₁.rank = S₁.card → A₁.rank = Fintype.card L → LinearIndependent ℝ (fun i : S₁ => table (.inr (.inl i.val)))) ∧
    (W₂.rank = S₂.card → A₂.rank = Fintype.card R → LinearIndependent ℝ (fun i : S₂ => table (.inr (.inr (.inl i.val))))) := by
  intro W₁ W₂ A₁ A₂ table
  constructor
  · intro hnum hbase
    have cols : (fun i : S₁ => table (.inr (.inl i.val))) = (A₁*W₁.transpose).col := by
      funext i a
      change (∑ j, w (.inr (.inl (i.val,j))) * α (.inl j) a) =
        ∑ j, α (.inl j) a * w (.inr (.inl (i.val,j)))
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [cols]
    exact enabled_bank_columns A₁ W₁ hbase (by simpa only [Fintype.card_coe] using hnum)
  · intro hnum hbase
    have cols : (fun i : S₂ => table (.inr (.inr (.inl i.val)))) = (A₂*W₂.transpose).col := by
      funext i a
      change (∑ j, w (.inr (.inr (i.val,j))) * α (.inr (.inl j)) a) =
        ∑ j, α (.inr (.inl j)) a * w (.inr (.inr (i.val,j)))
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [cols]
    exact enabled_bank_columns A₂ W₂ hbase (by simpa only [Fintype.card_coe] using hnum)

/-- Numerical rank of any actual bank sublist in its native labelling.
The same three sets of scalar cells can be retained in the other incidence
elections, with membership in the supplied numerical window. -/
theorem bank_numerics {K : ℕ} (w : RegisterCells O U A L B R → ℝ) (h : SmallRegisterRanks (J := J) K w)
    (S₁ : Finset A) (S₂ : Finset B) (h₁ : S₁.card ≤ K) (h₂ : S₂.card ≤ K) :
    (Matrix.of fun (i : S₁) (l : L) => w (.inr (.inl (i.val,l)))).rank = S₁.card ∧
    (Matrix.of fun (i : S₂) (r : R) => w (.inr (.inr (i.val,r)))).rank = S₂.card := by
  classical
  let inc₁ : A ↪ RegisteredNames O A B J := Function.Embedding.inl.trans Function.Embedding.inr
  let inc₂ : B ↪ RegisteredNames O A B J := (Function.Embedding.inl.trans Function.Embedding.inr).trans Function.Embedding.inr
  let F₁ := S₁.map inc₁
  let F₂ := S₂.map inc₂
  have hleft := (h F₁ (by simpa [F₁] using h₁)).2.1
  have hright := (h F₂ (by simpa [F₂] using h₂)).2.2
  let ord₁ : S₁ ≃ {i : A // inc₁ i ∈ F₁} := Equiv.subtypeEquivRight (fun i => by simp [F₁])
  let ord₂ : S₂ ≃ {i : B // inc₂ i ∈ F₂} := Equiv.subtypeEquivRight (fun i => by simp [F₂])
  let ML := Matrix.of fun (i : {i : A // inc₁ i ∈ F₁}) (l : L) => w (.inr (.inl (i.val,l)))
  let MR := Matrix.of fun (i : {i : B // inc₂ i ∈ F₂}) (r : R) => w (.inr (.inr (i.val,r)))
  constructor
  · calc
      _ = ML.rank := ML.rank_submatrix ord₁ (Equiv.refl L)
      _ = _ := hleft.trans ((Fintype.card_congr ord₁).symm.trans (Fintype.card_coe S₁))
  · calc
      _ = MR.rank := MR.rank_submatrix ord₂ (Equiv.refl R)
      _ = _ := hright.trans ((Fintype.card_congr ord₂).symm.trans (Fintype.card_coe S₂))

/-- One nonempty numerical window supplies all future small-list first
kernels and both true-bank tests. The choice of material chart and raw
fields follows this choice of numerical rows. -/
theorem elect_short_registers (K : ℕ) (h₀ : K ≤ Fintype.card U) (h₁ : K ≤ Fintype.card L)
    (h₂ : K ≤ Fintype.card R) (window : Set (RegisterCells O U A L B R → ℝ)) (ho : IsOpen window) (hne : window.Nonempty) :
    ∃ w ∈ window, SmallRegisterRanks (J := J) K w ∧
      ∀ (atlas : FiniteJetAtlas I₀ M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
        (f₀ : N → M → ℝ), (∀ j, ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ (f₀ j)) →
        ∀ (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ N)
          (e : Fin v ≃ RegisteredNames O A B J) (oL : Matrix O L ℝ) (oR : Matrix O R ℝ) (c : M),
          2*K ≤ n →
          let P := affineRegisteredPlaneTable atlas coords f₀ b names (Equiv.refl (Fin n)).toEmbedding c e oL oR w
          ∀ᵐ u ∂(volume : Measure (Fin p → ℝ)), ∀ y ∈ (extChartAt I₀ c).target, ∀ S : Finset (Fin v),
            S.card ≤ K → S.card ≤ ((Matrix.of (P (u,y))).submatrix id (Subtype.val : S → Fin v)).rank+1 := by
  obtain ⟨w,hw,hreg⟩ := electEverySmallRegisterSublist (J := J) K h₀ h₁ h₂ window ho hne
  exact ⟨w,hw,hreg,fun atlas coords f₀ hf b names e oL oR c hn =>
    ae_short_column_ranks w hreg oL oR e hn atlas coords f₀ hf b names c⟩

/-- Reusing an already elected numerical tuple in the bounded-rank sparse
Gram test. The same minor condition supplies the witness derivative for
all pivot stars at all ranks from 3 through 10000. -/
theorem bounded_sparse_fixed_numerics {a K C : ℕ} (w : RegisterCells O U A L B R → ℝ)
    (hw : SmallRegisterRanks (J := J) K w) (oL : Matrix O L ℝ) (oR : Matrix O R ℝ)
    (e : Fin v ≃ RegisteredNames O A B J) (hn : (absoluteBoundedSparseGramFee C).choose ≤ n)
    (ha : n-2 ≤ a) (hΔ : Δ ≤ C*(Nat.sqrt n+1)) (hK : 10000*(Δ+1) ≤ K)
    (star : Fin v → Finset (Fin v)) (hdeg : ∀ j, (star j).card ≤ Δ+1)
    (atlas : FiniteJetAtlas I₀ M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) (plane : Fin a ↪ Fin n) (c : M) :
    let P := affineRegisteredPlaneTable atlas coords f₀ b names plane c e oL oR w
    let host := univ ×ˢ (extChartAt I₀ c).target
    volume (Prod.fst '' {z ∈ host | ∃ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm ∧ D ≠ 0 ∧
      (∀ i j, j ∉ star i → D i j = 0) ∧ 3 ≤ D.rank ∧ D.rank ≤ 10000 ∧
      Matrix.of (P z)*D*(Matrix.of (P z)).transpose = 0}) = 0 := by
  intro P host
  let target := (extChartAt I₀ c).target
  let raw := affineRestrictedElementaryReadings atlas f₀ b names plane c
  let π := fun z : (Fin p → ℝ) × E => (coords z.1,z.2)
  let α := raw ∘ π
  let oU : Matrix O U ℝ := fun i u => w (.inl (i,u))
  let lef : Matrix A L ℝ := fun i l => w (.inr (.inl (i,l)))
  let rig : Matrix B R ℝ := fun i r => w (.inr (.inr (i,r)))
  let read := (registeredMaterialOrder (a := a) e).comp (registeredSampleMap a oL oR oU lef rig)
  have hπ : ContDiff ℝ ∞ π := (coords.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hraw := affineRestrictedElementaryReadings_regular atlas f₀ hf b names plane c
  have hopen := isOpen_extChartAt_target (I := I₀) c
  have hα : ContDiffOn ℝ ∞ α host := hraw.1.comp hπ.contDiffOn (fun _ hx => ⟨mem_univ _,hx.2⟩)
  have hdim : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  apply boundedRealSparseGram_projection_null C n hn ha Δ hΔ (by rw [hdim]; omega) star hdeg host
    (isOpen_univ.prod hopen) P (read.contDiff.comp_contDiffOn hα)
  intro r hr hr' i z u hp y hy
  let used := (Finset.univ.biUnion fun s => star (i s)).map e.toEmbedding
  have hused : used.card ≤ K := (sparseStarUnion_card star i e Δ hdeg).trans ((Nat.mul_le_mul_right _ hr').trans hK)
  obtain ⟨ho,hl,hg⟩ := hw used hused
  have hdiff := (hraw.1.contDiffAt ((isOpen_univ.prod hopen).mem_nhds
    (show (coords y.1,y.2) ∈ univ ×ˢ target from ⟨mem_univ _,hy.2⟩))).differentiableAt (by simp)
  have hslice : DifferentiableAt ℝ (fun q => raw (q,y.2)) (coords y.1) :=
    DifferentiableAt.comp (g := raw) (f := fun q => (q,y.2)) (coords y.1) hdiff
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (coords y.1) y.2).differentiableAt
  have hd : DifferentiableAt ℝ (fun q => α (q,y.2)) y.1 := hslice.comp _ coords.differentiableAt
  have hs : Function.Surjective (fderiv ℝ (fun q => α (q,y.2)) y.1) := by
    change Function.Surjective (fderiv ℝ ((fun q => raw (q,y.2)) ∘ fun t => coords t) y.1)
    rw [(hslice.hasFDerivAt.comp y.1 coords.toContinuousLinearMap.hasFDerivAt).fderiv]
    exact (hraw.2 (coords y.1) y.2 hy.2).comp coords.surjective
  have himp := registeredSparseFrame_submersive star i z u e oL oR oU lef rig (fun q => α (q,y.2)) y.1 hd hs hp ho hl hg
  have heq (q) : P (q,y.2) = fun a j => registerSynthesis oL oR oU lef rig (α (q,y.2)) (e j) a := by
    funext a j
    exact congrFun (congrFun (registeredSampleMap_apply oL oR oU lef rig (α (q,y.2))) (e j)) a
  simp_rw [heq]
  exact himp

/-- The prescribed real test plane restricts the very same material
array. All registered rows commute with this restriction, including the
old readings which mix the two masters with the unused basic block. -/
theorem prescribed_plane_eq {a : ℕ} (w : RegisterCells O U A L B R → ℝ) (oL : Matrix O L ℝ) (oR : Matrix O R ℝ)
    (e : Fin v ≃ RegisteredNames O A B J) (atlas : FiniteJetAtlas I₀ M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N) (f₀ : N → M → ℝ)
    (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ N) (plane : Fin a ↪ Fin n) (c : M)
    (z : (Fin p → ℝ) × E) :
    Matrix.of (affineRegisteredPlaneTable atlas coords f₀ b names plane c e oL oR w z) =
    (Matrix.of (affineRegisteredPlaneTable atlas coords f₀ b names (Equiv.refl (Fin n)).toEmbedding c e oL oR w z)).submatrix plane id := by
  let oU : Matrix O U ℝ := fun i u => w (.inl (i,u))
  let lef : Matrix A L ℝ := fun i l => w (.inr (.inl (i,l)))
  let rig : Matrix B R ℝ := fun i r => w (.inr (.inr (i,r)))
  let α := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding c (coords z.1,z.2)
  let α' := affineRestrictedElementaryReadings atlas f₀ b names plane c (coords z.1,z.2)
  ext i j
  change registeredSampleMap a oL oR oU lef rig α' (e j) i =
    registeredSampleMap n oL oR oU lef rig α (e j) (plane i)
  rw [registeredSampleMap_apply,registeredSampleMap_apply]
  rcases e j with o | (l | (r | h)) <;> rfl

/-- At one numerical tuple and one raw affine parameter, every bounded
form vanishing on the full material source has rank at most two, and the
two-null first kernel on every pair of true supports has dimension at most
one. The plane restriction, the source, and the two support tests use the
identical table throughout. -/
theorem ae_bounded_sparse_null_pair {a K C : ℕ} (w : RegisterCells O U A L B R → ℝ)
    (hw : SmallRegisterRanks (J := J) K w) (oL : Matrix O L ℝ) (oR : Matrix O R ℝ)
    (e : Fin v ≃ RegisteredNames O A B J) (hn : (absoluteBoundedSparseGramFee C).choose ≤ n)
    (ha : n-2 ≤ a) (hΔ : Δ ≤ C*(Nat.sqrt n+1)) (hK : 10000*(Δ+1) ≤ K) (hsize : 2*K ≤ n)
    (stars : Fin v → Finset (Fin v)) (hdeg : ∀ j, (stars j).card ≤ Δ+1)
    (atlas : FiniteJetAtlas I₀ M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) (plane : Fin a ↪ Fin n) (c : M) :
    let F := affineRegisteredPlaneTable atlas coords f₀ b names (Equiv.refl (Fin n)).toEmbedding c e oL oR w
    ∀ᵐ u ∂(volume : Measure (Fin p → ℝ)), ∀ y ∈ (extChartAt I₀ c).target,
      let P := Matrix.of (F (u,y))
      ∀ D T : Matrix (Fin v) (Fin v) ℝ, D.IsSymm → T.IsSymm → D.rank ≤ 10000 → T.rank ≤ 10000 →
        (∀ i j, j ∉ stars i → D i j = 0) → (∀ i j, j ∉ stars i → T i j = 0) →
        P*D*P.transpose = 0 → P*T*P.transpose = 0 →
          D.rank ≤ 2 ∧ T.rank ≤ 2 ∧ Module.finrank ℝ (Funded.supportedFirstKernel P (columnSet D ∪ columnSet T)) ≤ 1 := by
  intro F
  let planeTable := affineRegisteredPlaneTable atlas coords f₀ b names plane c e oL oR w
  have hsp := bounded_sparse_fixed_numerics w hw oL oR e hn ha hΔ hK stars hdeg atlas coords f₀ hf b names plane c
  have hshort := ae_registered_pair_kernel w hw oL oR e hsize atlas coords f₀ hf b names c
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hsp,hshort] with u hu hus
  intro y hy P D T hD hT hrD hrT hsD hsT hPD hPT
  have reduce (Z : Matrix (Fin v) (Fin v) ℝ) (hz : Z.IsSymm) (hr : Z.rank ≤ 10000)
      (hs : ∀ i j, j ∉ stars i → Z i j = 0) (hPZ : P*Z*P.transpose = 0) : Z.rank ≤ 2 := by
    by_contra! hg
    have hnz : Z ≠ 0 := by rintro rfl; simp at hg
    have hpz : Matrix.of (planeTable (u,y))*Z*(Matrix.of (planeTable (u,y))).transpose = 0 := by
      rw [prescribed_plane_eq]
      change (P*Z*P.transpose).submatrix plane plane = 0
      rw [hPZ]
      rfl
    exact hu ⟨(u,y),⟨⟨mem_univ _,hy⟩,Z,hz,hnz,hs,by omega,hr,hpz⟩,rfl⟩
  have h₁ := reduce D hD hrD hsD hPD
  have h₂ := reduce T hT hrT hsT hPT
  exact ⟨h₁,h₂,hus y hy Δ (by omega) stars hdeg D T hD hT h₁ h₂ hsD hsT⟩

/-- Regularity and actual fixed-mark parameter surjectivity of every
selected rectangular sublist of a pre-elected numerical table. Consumers
may use exactly this family for raw-and-detector joint projections. -/
theorem affine_short_lists_regular {K : ℕ} (w : RegisterCells O U A L B R → ℝ)
    (hw : SmallRegisterRanks (J := J) K w) (oL : Matrix O L ℝ) (oR : Matrix O R ℝ)
    (e : Fin v ≃ RegisteredNames O A B J) (atlas : FiniteJetAtlas I₀ M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N) (f₀ : N → M → ℝ)
    (hf : ∀ j, ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) (c : M) :
    let P := affineRegisteredPlaneTable atlas coords f₀ b names (Equiv.refl (Fin n)).toEmbedding c e oL oR w
    let V := univ ×ˢ (extChartAt I₀ c).target
    ContDiffOn ℝ ∞ P V ∧ ∀ s ≤ K, ∀ i : Fin s ↪ Fin v, ∀ z ∈ V,
      Function.Surjective (fderiv ℝ (fun r => selectedComplementColumns i (P (r,z.2))) z.1) := by
  intro P V
  let plane := (Equiv.refl (Fin n)).toEmbedding
  let raw := affineRestrictedElementaryReadings atlas f₀ b names plane c
  let π := fun z : (Fin p → ℝ) × E => (coords z.1,z.2)
  let read := (registeredMaterialOrder (a := n) e).comp (registeredSampleMap n oL oR
    (fun i u => w (.inl (i,u))) (fun i l => w (.inr (.inl (i,l)))) (fun i r => w (.inr (.inr (i,r)))))
  have hπ : ContDiff ℝ ∞ π := (coords.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hraw := affineRestrictedElementaryReadings_regular atlas f₀ hf b names plane c
  have he := isOpen_extChartAt_target (I := I₀) c
  refine ⟨read.contDiff.comp_contDiffOn (hraw.1.comp hπ.contDiffOn (fun _ h => ⟨mem_univ _,h.2⟩)),?_⟩
  intro s hs i z hz
  let F := selectedRead (n := n) w oL oR e i
  have hd := (hraw.1.contDiffAt ((isOpen_univ.prod he).mem_nhds
    (show (coords z.1,z.2) ∈ univ ×ˢ (extChartAt I₀ c).target from ⟨mem_univ _,hz.2⟩))).differentiableAt (by simp)
  have hslice : DifferentiableAt ℝ (fun q => raw (q,z.2)) (coords z.1) :=
    DifferentiableAt.comp (g := raw) (f := fun q => (q,z.2)) (coords z.1) hd
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (coords z.1) z.2).differentiableAt
  change Function.Surjective (fderiv ℝ (((fun s => F s) ∘ fun r => raw (r,z.2)) ∘ fun t => coords t) z.1)
  rw [((F.hasFDerivAt.comp (coords z.1) hslice.hasFDerivAt).comp z.1 coords.toContinuousLinearMap.hasFDerivAt).fderiv]
  exact (selectedRead_surjective w hw oL oR e i hs).comp ((hraw.2 (coords z.1) z.2 hz.2).comp coords.surjective)

end Registered

end CriticalEmbedding.Incidence.RegisteredShort
