import CriticalEmbedding.Coefficients.ColoredSiteElection
import CriticalEmbedding.Incidence.JointBaselineDetector

/-! Elect the raw tuple before the eligible material cover. A deficient
short first list supplies a projective witness with j-1 free entries.
On a d+1 tie the shifted label scores lie in the kernel of d independent
differences. Parametrizing this kernel leaves q-d free label offsets.
These two reductions apply on the same joint incidence. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Module Function Matrix Filter MeasureTheory Manifold Incidence Incidence.JointDetector Continuation
open scoped Classical ContDiff Topology BigOperators AtlasParameterInstances

variable {p n q d k v : ℕ}

private abbrev OffsetSource (p : ℕ) (X : Type*) {k d q : ℕ} (j : Fin k) (e : Fin (d+1) ↪ Fin q) :=
  (Fin p → ℝ) × X × PencilWitnessCoordinates j × (tieDifferences e).ker

private def offsetBase {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : Fin k) (e : Fin (d+1) ↪ Fin q) : OffsetSource p X j e →L[ℝ] (Fin p → ℝ) × X :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private theorem offsetCoordinates_smooth (p q : ℕ) : ContDiff ℝ ∞ (jointParameterCoordinates p q) := by
  apply contDiff_pi.mpr
  intro i
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  rcases a with i | i
  · have eq : (fun z : (Fin p → ℝ) × (Fin q → ℝ) =>
        jointParameterCoordinates p q z (finSumFinEquiv (Sum.inl i))) = (fun z => z.1 i) :=
      funext fun z => jointParameterCoordinates_apply z.1 z.2 (Sum.inl i)
    rw [eq]
    fun_prop
  · have eq : (fun z : (Fin p → ℝ) × (Fin q → ℝ) =>
        jointParameterCoordinates p q z (finSumFinEquiv (Sum.inr i))) = (fun z => z.2 i) :=
      funext fun z => jointParameterCoordinates_apply z.1 z.2 (Sum.inr i)
    rw [eq]
    fun_prop

theorem tieDifferences_kernel_dimension (e : Fin (d+1) ↪ Fin q) :
    Module.finrank ℝ (tieDifferences e).ker + d = q := by
  have h := (tieDifferences e).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (tieDifferences_surjective e),finrank_top] at h
  simpa only [Module.finrank_fin_fun, add_comm] using h

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- One original cut-off tuple, one normalized deficiency and one tie.
The projection recovers the actual offsets by subtracting the known
cutoff values from the free kernel vector. -/
theorem short_list_tie_projection_null
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (read : (Fin p → ℝ) × X → RectBlock n k) (hr : ContDiffOn ℝ ∞ read U)
    (hsub : ∀ z ∈ U, Surjective (fderiv ℝ (fun r => read (r,z.2)) z.1))
    (weight : (Fin p → ℝ) × X → Fin q → ℝ) (hw : ContDiffOn ℝ ∞ weight U)
    (e : Fin (d+1) ↪ Fin q) (hfee : Module.finrank ℝ X + (k-1) < n+d) :
    volume (jointParameterCoordinates p q '' {z | ∃ x : X, (z.1,x) ∈ U ∧
      (Matrix.of (read (z.1,x))).rank < k ∧ tieDifferences e (z.2 + weight (z.1,x)) = 0}) = 0 := by
  let Z (j : Fin k) := OffsetSource p X j e
  let pi (j : Fin k) := offsetBase (p := p) (X := X) j e
  let O (j : Fin k) := pi j ⁻¹' U
  let F (j : Fin k) (z : Z j) := (Matrix.of (read (pi j z))).mulVec (normalizedPencilCoefficients j z.2.2.1)
  let out (j : Fin k) (z : Z j) := jointParameterCoordinates p q (z.1,z.2.2.2.val - weight (pi j z))
  have hnull (j : Fin k) : volume (out j '' (O j ∩ F j ⁻¹' {0})) = 0 := by
    have ho : IsOpen (O j) := hU.preimage (pi j).continuous
    have hr' := hr.comp (pi j).contDiff.contDiffOn (mapsTo_preimage _ _)
    have hw' := hw.comp (pi j).contDiff.contDiffOn (mapsTo_preimage _ _)
    have hnorm : ContDiff ℝ ∞ (fun z : Z j => normalizedPencilCoefficients j z.2.2.1) :=
      (contDiff_normalizedPencilCoefficients j).comp (by fun_prop)
    have hF : ContDiffOn ℝ ∞ (F j) (O j) := by
      apply contDiffOn_pi.mpr
      intro a
      change ContDiffOn ℝ ∞ (fun z : Z j =>
        ∑ i, read (pi j z) a i * normalizedPencilCoefficients j z.2.2.1 i) (O j)
      apply ContDiffOn.sum
      intro i _
      exact (contDiffOn_pi.mp (contDiffOn_pi.mp hr' a) i).mul (contDiff_pi.mp hnorm i).contDiffOn
    have hfree : ContDiff ℝ ∞ (fun z : Z j => (z.2.2.2 : Fin q → ℝ)) :=
      (tieDifferences e).ker.subtypeL.contDiff.comp (by fun_prop)
    have hout : ContDiffOn ℝ ∞ (out j) (O j) := (offsetCoordinates_smooth p q).comp_contDiffOn
      (contDiff_fst.contDiffOn.prodMk (hfree.contDiffOn.sub hw'))
    apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume _ _
    intro z hz
    have hPi : (z.1,z.2.1) ∈ U := hz.1
    have hread := (hr.contDiffAt (hU.mem_nhds hPi)).differentiableAt (by simp)
    have hslice : DifferentiableAt ℝ (fun r => read (r,z.2.1)) z.1 :=
      DifferentiableAt.comp (g := read) (f := fun r => (r,z.2.1)) z.1 hread
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2.1).differentiableAt
    have hfull := ((hF.contDiffAt (ho.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
    let u := normalizedPencilCoefficients j z.2.2.1
    let R := kernelRead (n := n) u
    have hR : Surjective R := kernelRead_surjective u j (by simp [u,normalizedPencilCoefficients])
    have fix := (hfull.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv
    have hfix : (fun r => F j (r,z.2)) = (fun r => R (read (r,z.2.1))) := funext fun _ =>
      (kernelRead_apply _ _).symm
    change fderiv ℝ (fun r => F j (r,z.2)) z.1 = _ at fix
    have hder : fderiv ℝ (fun r => R (read (r,z.2.1))) z.1 =
        R.comp (fderiv ℝ (fun r => read (r,z.2.1)) z.1) :=
      (R.hasFDerivAt.comp z.1 hslice.hasFDerivAt).fderiv
    rw [hfix,hder] at fix
    have hs : Surjective (fderiv ℝ (F j) z) := by
      intro y
      obtain ⟨r,hr⟩ := (hR.comp (hsub _ hPi)) y
      exact ⟨(r,0),(DFunLike.congr_fun fix r).symm.trans hr⟩
    have hdim : Module.finrank ℝ (Z j) < p+q+
        Module.finrank ℝ (LinearMap.range (fderiv ℝ (F j) z).toLinearMap) := by
      rw [LinearMap.range_eq_top.mpr hs,finrank_top]
      simp only [Z,OffsetSource,Module.finrank_prod,Module.finrank_fin_fun,pencilWitnessCoordinates_finrank]
      have hker := tieDifferences_kernel_dimension e
      omega
    obtain ⟨V,hV,hzV,_,hlocal⟩ := GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
      ho hF hout hz.1 hz.2 hdim
    refine ⟨V,hV,hzV,measure_mono_null ?_ hlocal⟩
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,⟨hy.2,hy.1.2⟩,rfl⟩
  apply measure_mono_null (t := ⋃ j, out j '' (O j ∩ F j ⁻¹' {0})) _ (measure_iUnion_null hnull)
  rintro _ ⟨⟨r,a⟩,⟨x,hx,hdef,htie⟩,rfl⟩
  obtain ⟨j,u,hu⟩ := deficientColumns_have_kernelChart _ hdef
  let y : (tieDifferences e).ker := ⟨a+weight (r,x),htie⟩
  let z : Z j := (r,x,u,y)
  refine mem_iUnion.mpr ⟨j,z,⟨hx,hu⟩,?_⟩
  change jointParameterCoordinates p q (r,(a+weight (r,x))-weight (r,x)) = _
  rw [add_sub_cancel_right]

/-- Fubini takes the offset section only after the raw family has been
fixed. The genuine short witness may be chosen at the actual point. -/
theorem ae_offsets_avoid_short_ties
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (P : (Fin p → ℝ) × X → RectBlock n v) (K : ℕ) (hP : ShortListRegular U P K)
    (weight : (Fin p → ℝ) × X → Fin q → ℝ) (hw : ContDiffOn ℝ ∞ weight U)
    (hfee : Module.finrank ℝ X + (K-1) < n+d) :
    ∀ᵐ r ∂(volume : Measure (Fin p → ℝ)), ∀ᵐ a ∂(volume : Measure (Fin q → ℝ)), ∀ x, (r,x) ∈ U →
      ShortWitness K (P (r,x)) → ∀ e : Fin (d+1) ↪ Fin q, tieDifferences e (a + weight (r,x)) ≠ 0 := by
  let bad (s : Fin (K+1)) (i : Fin s.val ↪ Fin v) (e : Fin (d+1) ↪ Fin q) :=
    jointParameterCoordinates p q '' {z | ∃ x : X, (z.1,x) ∈ U ∧
      (Matrix.of (selectedComplementColumns i (P (z.1,x)))).rank < s.val ∧ tieDifferences e (z.2+weight (z.1,x)) = 0}
  have hbad (s : Fin (K+1)) (i : Fin s.val ↪ Fin v) (e : Fin (d+1) ↪ Fin q) : volume (bad s i e) = 0 :=
    short_list_tie_projection_null U hU _ ((selectedComplementColumns i).contDiff.comp_contDiffOn hP.1)
      (hP.2 s.val (by have := s.isLt; omega) i) weight hw e (by have := s.isLt; omega)
  have hnull := measure_iUnion_null (fun s => measure_iUnion_null (fun i => measure_iUnion_null (hbad s i)))
  have hpair := (measurePreserving_jointParameterCoordinates p q).quasiMeasurePreserving.ae
    (measure_eq_zero_iff_ae_notMem.mp hnull)
  have slices := Measure.ae_ae_of_ae_prod (p := fun z =>
    jointParameterCoordinates p q z ∉ ⋃ s, ⋃ i, ⋃ e, bad s i e) hpair
  filter_upwards [slices] with r hr
  filter_upwards [hr] with a ha
  rintro x hx ⟨s,i,hi⟩ e he
  exact ha (mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨e,(r,a),⟨x,hx,hi,he⟩,rfl⟩⟩⟩)

section CountablePrograms

variable {M H E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [Countable T]

/-- A single conull set of original raw parameters handles every later
eligible cover, even though the material set itself can depend on the raw
tuple. The only families entering Fubini are the countable chart tests and
the countable menu of cutoff arrays selected before the raw parameters. -/
theorem ae_short_incidence_has_colored_sites
    (p n q d K : ℕ) (v : T → ℕ)
    (U : T → Set ((Fin p → ℝ) × X)) (hU : ∀ t, IsOpen (U t))
    (P : ∀ t, (Fin p → ℝ) × X → RectBlock n (v t)) (hP : ∀ t, ShortListRegular (U t) (P t) K)
    (mark : T → (Fin p → ℝ) × X → M)
    (hmark : ∀ t, ContMDiffOn 𝓘(ℝ,(Fin p → ℝ) × X) I ∞ (mark t) (U t))
    (hfee : Module.finrank ℝ X + (K-1) < n+d) :
    ∀ᵐ r ∂(volume : Measure (Fin p → ℝ)), ∀ Z : Set M, IsCompact Z →
      (∀ x ∈ Z, ∃ t y, (r,y) ∈ U t ∧ mark t (r,y) = x ∧ ShortWitness K (P t (r,y))) →
      HasColoredMaterialSites q d Z := by
  obtain ⟨menu,hmenu,hm,select⟩ := preselect_colored_site_test (M := M) I q d
  letI : Countable menu := hmenu.to_subtype
  let weights (f : menu) (t : T) (z : (Fin p → ℝ) × X) (i : Fin q) := f.val i (mark t z)
  have hw (f : menu) (t : T) : ContDiffOn ℝ ∞ (weights f t) (U t) := by
    exact contDiffOn_pi.mpr fun i => ((hm f.val f.property i).comp_contMDiffOn (hmark t)).contDiffOn
  let good (f : menu) (t : T) (r : Fin p → ℝ) (a : Fin q → ℝ) :=
    ∀ x, (r,x) ∈ U t → ShortWitness K (P t (r,x)) → ∀ e : Fin (d+1) ↪ Fin q,
      tieDifferences e (a+weights f t (r,x)) ≠ 0
  have hall : ∀ᵐ r ∂(volume : Measure (Fin p → ℝ)), ∀ f : menu, ∀ t : T,
      ∀ᵐ a ∂(volume : Measure (Fin q → ℝ)), good f t r a :=
    ae_all_iff.mpr fun f => ae_all_iff.mpr fun t =>
      ae_offsets_avoid_short_ties (U t) (hU t) (P t) K (hP t) (weights f t) (hw f t) hfee
  let box := ⋂ i : Fin q, {a : Fin q → ℝ | |a i| < 1/4}
  have hbox : IsOpen box := isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).abs continuous_const
  have hpos : 0 < volume box := hbox.measure_pos volume ⟨0,mem_iInter.mpr (fun _ => by norm_num)⟩
  filter_upwards [hall] with r hr
  intro Z hZ hcovered eligible hopen hcov
  apply select Z hZ eligible hopen hcov
  intro f hf
  let g : menu := ⟨f,hf⟩
  have hg : ∀ᵐ a ∂(volume : Measure (Fin q → ℝ)), ∀ t : T, good g t r a := ae_all_iff.mpr (hr g)
  obtain ⟨a,ha,hgood⟩ := ((frequently_ae_mem_iff.mpr hpos.ne').and_eventually hg).exists
  refine ⟨a,fun i => mem_iInter.mp ha i,?_⟩
  intro x hx e htie
  obtain ⟨t,y,hy,hmark,hshort⟩ := hcovered x hx
  apply hgood t y hy hshort e
  funext j
  change (a (e j.succ)+f (e j.succ) (mark t (r,y))) - (a (e 0)+f (e 0) (mark t (r,y))) = 0
  rw [hmark]
  exact sub_eq_zero.mpr (htie j.succ)

end CountablePrograms

section Registered

variable {O A B L R U J E H M N : Type*}
  [Fintype O] [Fintype A] [Fintype B] [Fintype L] [Fintype R] [Fintype U] [Fintype J] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

/-- The globally perturbed registered scalar tuple itself provides the
short-list submersions in every material chart. Only an actual deficient
list at a loss point must be identified by the baseline classification. -/
theorem ae_affine_registered_colored_sites {K : ℕ}
    (w : RegisterCells O U A L B R → ℝ) (hw : RegisteredShort.SmallRegisterRanks (J := J) K w)
    (oL : Matrix O L ℝ) (oR : Matrix O R ℝ) (e : Fin v ≃ RegisteredNames O A B J)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ N)
    (q d : ℕ) (hd : K-1 < d) :
    let P (c : atlas.centers) := affineRegisteredPlaneTable atlas coords f₀ b names (Equiv.refl (Fin n)).toEmbedding c.val e oL oR w
    ∀ᵐ r ∂(volume : Measure (Fin p → ℝ)), ∀ Z : Set M, IsCompact Z →
      (∀ x ∈ Z, ∃ c : atlas.centers, x ∈ (extChartAt I c.val).source ∧ ShortWitness K (P c (r,extChartAt I c.val x))) →
      HasColoredMaterialSites q d Z := by
  intro P
  let V (c : atlas.centers) := (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I c.val).target
  have hV (c : atlas.centers) : IsOpen (V c) := isOpen_univ.prod (isOpen_extChartAt_target (I := I) _)
  let mark (c : atlas.centers) (z : (Fin p → ℝ) × E) := (extChartAt I c.val).symm z.2
  have hm (c : atlas.centers) : ContMDiffOn 𝓘(ℝ,(Fin p → ℝ) × E) I ∞ (mark c) (V c) :=
    (contMDiffOn_extChartAt_symm c.val).comp contDiff_snd.contMDiff.contMDiffOn (fun _ hx => hx.2)
  have hP (c : atlas.centers) : ShortListRegular (V c) (P c) K :=
    RegisteredShort.affine_short_lists_regular w hw oL oR e atlas coords f₀ hf b names c.val
  have he : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have hdim : Module.finrank ℝ E + (K-1) < n+d := by omega
  have hfine := ae_short_incidence_has_colored_sites I p n q d K (fun _ : atlas.centers => v) V hV P hP mark hm hdim
  filter_upwards [hfine] with r hr
  intro Z hZ hcovered
  apply hr Z hZ
  intro x hx
  obtain ⟨c,hx,hc⟩ := hcovered x hx
  let F := extChartAt I c.val
  exact ⟨c,F x,⟨mem_univ _,F.map_source hx⟩,F.left_inv hx,hc⟩

end Registered

#print axioms short_list_tie_projection_null
#print axioms ae_short_incidence_has_colored_sites
#print axioms ae_affine_registered_colored_sites

end CriticalEmbedding.Coefficients
