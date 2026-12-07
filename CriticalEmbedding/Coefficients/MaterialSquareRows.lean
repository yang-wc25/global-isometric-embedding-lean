import CriticalEmbedding.Coefficients.InstalledSiteWindow

/-! A finite coordinate realization of the true material firsts and their
symmetric squares. The original finite jet atlas supplies tangent tests
spanning each fiber on one plateau. No global frame or background
Riemannian inner product on the material cotangent bundle is needed. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Function Bundle Filter Manifold Incidence Continuation
open scoped Classical Topology ContDiff BigOperators

section MaterialFrame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {n : ℕ}

abbrev AtlasDirection (A : FiniteJetAtlas I M) (n : ℕ) := A.centers × Fin n

theorem chart_tangent_equiv {c x : M} (hx : x ∈ (extChartAt I c).source) :
    ∃ T : TangentSpace I x ≃L[ℝ] E, (T : TangentSpace I x →L[ℝ] E) = mvfderiv I (extChartAt I c) x := by
  obtain ⟨D,hD⟩ := isInvertible_mfderiv_extChartAt hx
  refine ⟨D.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I c x)), ?_⟩
  unfold mvfderiv
  rw [← hD]
  rfl

/-- Transport precisely the chosen coordinate basis to the material
tangent fiber in this chart. -/
def materialChartBasis (b : Module.Basis (Fin n) ℝ E) {c x : M} (hx : x ∈ (extChartAt I c).source) :
    Module.Basis (Fin n) ℝ (TangentSpace I x) := b.map (chart_tangent_equiv hx).choose.symm.toLinearEquiv

theorem materialChartBasis_first (b : Module.Basis (Fin n) ℝ E) {c x : M} (hx : x ∈ (extChartAt I c).source)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (i : Fin n) :
    mvfderiv I f x (materialChartBasis b hx i) = fderiv ℝ (f ∘ (extChartAt I c).symm) (extChartAt I c x) (b i) := by
  rw [mvfderiv_eq_chart_first hx (hf.mdifferentiableAt (by simp)),← (chart_tangent_equiv hx).choose_spec]
  simp [materialChartBasis]

/-- The cutoff is present in the vector as well as in its scalar
coordinates. Its value away from the chart is fixed to zero. -/
def atlasDirectionVector (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (x : M)
    (s : AtlasDirection A n) : TangentSpace I x :=
  if hx : x ∈ (extChartAt I (s.1 : M)).source then
    A.bump s.1 x • (chart_tangent_equiv hx).choose.symm (b s.2)
  else 0

/-- The finite family of material tangent tests determines every linear
map, since one of its chart blocks is an entire transported basis. -/
theorem atlasDirection_ext {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (x : M)
    (L : TangentSpace I x →ₗ[ℝ] F) (h : ∀ s, L (atlasDirectionVector A b x s) = 0) : L = 0 := by
  obtain ⟨c,hx,hp⟩ := A.covers x
  let T := (chart_tangent_equiv hx).choose
  apply (b.map T.symm.toLinearEquiv).ext
  intro i
  have hu : A.bump c x = 1 := hp.eq_of_nhds
  change L (T.symm (b i)) = 0
  have he : atlasDirectionVector A b x (c,i) = T.symm (b i) := by
    simp only [atlasDirectionVector,dif_pos hx,hu,one_smul,T]
  simpa only [he] using h (c,i)

theorem atlasDirection_pair_ext (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (x : M)
    (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (h : ∀ s t, B (atlasDirectionVector A b x s) (atlasDirectionVector A b x t) = 0) : B = 0 :=
  atlasDirection_ext A b x B (fun s => atlasDirection_ext A b x _ (h s))

def atlasScalarFirst (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (f : M → ℝ)
    (x : M) (s : AtlasDirection A n) : ℝ :=
  A.bump s.1 x * fderiv ℝ (f ∘ (extChartAt I (s.1 : M)).symm) ((extChartAt I (s.1 : M)) x) (b s.2)

theorem atlasScalarFirst_intrinsic (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (x : M) (s : AtlasDirection A n) :
    atlasScalarFirst A b f x s = mvfderiv I f x (atlasDirectionVector A b x s) := by
  by_cases hx : x ∈ (extChartAt I (s.1 : M)).source
  · simp only [atlasDirectionVector,dif_pos hx,map_smul,smul_eq_mul,atlasScalarFirst]
    exact congrArg (fun r : ℝ => A.bump s.1 x * r) (materialChartBasis_first b hx f hf s.2).symm
  · have hz : A.bump s.1 x = 0 := by
      by_contra h
      exact hx ((A.bump s.1).tsupport_subset_extChartAt_source (subset_tsupport _ h))
    simp [atlasDirectionVector,atlasScalarFirst,hx,hz]

theorem atlasScalarFirst_contMDiff (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (s : AtlasDirection A n) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => atlasScalarFirst A b f x s) := by
  let e := extChartAt I (s.1 : M)
  have hg : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target := (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm _)).contDiffOn
  have hd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (f ∘ e.symm) y) e.target :=
    hg.fderiv_of_isOpen (isOpen_extChartAt_target (I := I) _) (by simp)
  apply (A.bump s.1).contMDiff_smul
  exact (hd.clm_apply contDiffOn_const).contMDiffOn.comp contMDiffOn_extChartAt (fun _ hx =>
    e.map_source (by simpa only [e,extChartAt_source] using hx))

def atlasFirstSection (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (f : M → ℝ) (x : M) :
    EuclideanSpace ℝ (AtlasDirection A n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : AtlasDirection A n => ℝ)).symm (atlasScalarFirst A b f x)

def atlasSquareSection (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (f : M → ℝ) (x : M) :
    EuclideanSpace ℝ (AtlasDirection A n × AtlasDirection A n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : AtlasDirection A n × AtlasDirection A n => ℝ)).symm
    (fun st => atlasScalarFirst A b f x st.1 * atlasScalarFirst A b f x st.2)

theorem atlasFirstSection_continuous (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) : Continuous (atlasFirstSection A b f) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : AtlasDirection A n => ℝ)).symm.continuous.comp
    (continuous_pi fun s => (atlasScalarFirst_contMDiff A b f hf s).continuous)

theorem atlasSquareSection_continuous (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) : Continuous (atlasSquareSection A b f) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : AtlasDirection A n × AtlasDirection A n => ℝ)).symm.continuous.comp
    (continuous_pi fun st => (atlasScalarFirst_contMDiff A b f hf st.1).continuous.mul
      (atlasScalarFirst_contMDiff A b f hf st.2).continuous)

def intrinsicScalarFirst (f : M → ℝ) (x : M) : TangentSpace I x →ₗ[ℝ] ℝ := (mvfderiv I f x).toLinearMap

def intrinsicScalarSquare (f : M → ℝ) (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (intrinsicScalarFirst (I := I) f x).smulRight (intrinsicScalarFirst (I := I) f x)

/-- Evaluation of every material bilinear form on the ordered pairs
of atlas directions, in the coordinate space used by the square rows. -/
def atlasBilinearRead (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) →ₗ[ℝ]
      EuclideanSpace ℝ (AtlasDirection A n × AtlasDirection A n) :=
  let read : LinearMap.BilinForm ℝ (TangentSpace I x) →ₗ[ℝ]
      ((AtlasDirection A n × AtlasDirection A n) → ℝ) := {
    toFun := fun B st => B (atlasDirectionVector A b x st.1) (atlasDirectionVector A b x st.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let pack := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : AtlasDirection A n × AtlasDirection A n => ℝ)).symm
  pack.toLinearEquiv.toLinearMap.comp read

theorem atlasBilinearRead_injective (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (x : M) :
    Injective (atlasBilinearRead A b x) := by
  intro B C he
  apply sub_eq_zero.mp
  apply atlasDirection_pair_ext A b x (B-C)
  intro s t
  have same := congrArg (fun w : EuclideanSpace ℝ (AtlasDirection A n × AtlasDirection A n) => w (s,t)) he
  change B (atlasDirectionVector A b x s) (atlasDirectionVector A b x t) -
    C (atlasDirectionVector A b x s) (atlasDirectionVector A b x t) = 0
  exact sub_eq_zero.mpr same

theorem atlasBilinearRead_square (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (x : M) :
    atlasBilinearRead A b x (intrinsicScalarSquare (I := I) f x) = atlasSquareSection A b f x := by
  apply PiLp.ext
  intro st
  change mvfderiv I f x (atlasDirectionVector A b x st.1) * mvfderiv I f x (atlasDirectionVector A b x st.2) =
    atlasScalarFirst A b f x st.1 * atlasScalarFirst A b f x st.2
  rw [atlasScalarFirst_intrinsic A b f hf x st.1,atlasScalarFirst_intrinsic A b f hf x st.2]

variable {J : Type*} [Fintype J]

theorem atlasFirstSection_relation (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : J → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i)) (x : M) (w : J → ℝ) :
    (∑ i, w i • atlasFirstSection A b (F i) x) = 0 ↔
      (∑ i, w i • intrinsicScalarFirst (I := I) (F i) x) = 0 := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : AtlasDirection A n => ℝ)
  have ha (i : J) (s : AtlasDirection A n) := atlasScalarFirst_intrinsic A b (F i) (hf i) x s
  have h (s : AtlasDirection A n) : e (∑ i, w i • atlasFirstSection A b (F i) x) s =
        (∑ i, w i • intrinsicScalarFirst (I := I) (F i) x) (atlasDirectionVector A b x s) := by
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      atlasFirstSection,e,ContinuousLinearEquiv.apply_symm_apply,intrinsicScalarFirst,
      ContinuousLinearMap.coe_coe,ha]
  constructor
  · intro hh
    exact atlasDirection_ext A b x _ fun s => by simpa [hh] using (h s).symm
  · intro hh
    apply e.injective
    ext s
    simpa [hh] using h s

theorem atlasSquareSection_relation (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : J → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i)) (x : M) (w : J → ℝ) :
    (∑ i, w i • atlasSquareSection A b (F i) x) = 0 ↔
      (∑ i, w i • intrinsicScalarSquare (I := I) (F i) x) = 0 := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : AtlasDirection A n × AtlasDirection A n => ℝ)
  have ha (i : J) (s : AtlasDirection A n) := atlasScalarFirst_intrinsic A b (F i) (hf i) x s
  have h (s t : AtlasDirection A n) : e (∑ i, w i • atlasSquareSection A b (F i) x) (s,t) =
        (∑ i, w i • intrinsicScalarSquare (I := I) (F i) x) (atlasDirectionVector A b x s) (atlasDirectionVector A b x t) := by
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      atlasSquareSection,e,ContinuousLinearEquiv.apply_symm_apply,intrinsicScalarSquare,LinearMap.smulRight_apply,
      intrinsicScalarFirst,ContinuousLinearMap.coe_coe,smul_eq_mul,
      ha]
  constructor
  · intro hh
    exact atlasDirection_pair_ext A b x _ fun s t => by simpa [hh] using (h s t).symm
  · intro hh
    apply e.injective
    ext st
    simpa [hh] using h st.1 st.2

/-- Independence on any finite sublist follows from the exact square relation
in its own coefficient space. No choice of complementary positions enters this lemma. -/
theorem atlasSquareSection_linearIndependent (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : J → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i)) (x : M) :
    LinearIndependent ℝ (fun i => atlasSquareSection A b (F i) x) ↔
      LinearIndependent ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x) := by
  let v : J → LinearMap.BilinForm ℝ (TangentSpace I x) := fun i => intrinsicScalarSquare (I := I) (F i) x
  let T := atlasBilinearRead A b x
  have he : (fun i : J => atlasSquareSection A b (F i) x) = T ∘ v :=
    funext fun i => (atlasBilinearRead_square A b (F i) (hf i) x).symm
  rw [he]
  exact T.linearIndependent_iff_of_injOn (v := v) (atlasBilinearRead_injective A b x).injOn

end MaterialFrame

section TrueSites

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance {n : ℕ} (hn : 0 < n) : Fintype (OldRows.Edge (OldRetainedInc (n := n) hn)) := Fintype.ofFinite _
open Incidence.OldClassification

variable {E H M O T : Type*} [Fintype O] [Countable T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] {n q : ℕ}

def intrinsicSquareLoss (F : Fin q → M → ℝ) : Set M :=
  {x | ∃ w : Fin q → ℝ, w ≠ 0 ∧ (∑ i, w i • intrinsicScalarSquare (I := I) (F i) x) = 0}

theorem atlasSquareSection_loss (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : Fin q → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i)) :
    materialLoss (fun x i => atlasSquareSection A b (F i) x) = intrinsicSquareLoss (I := I) F := by
  ext x
  rw [mem_materialLoss_iff]
  exact exists_congr fun w => and_congr_right fun _ => atlasSquareSection_relation A b F hf x w

/-- All inputs refer to actual scalar differentials and intrinsic
quadratic tensors. The finite array used in compactness and site
election is produced from the original atlas inside the proof. -/
theorem exists_intrinsic_scalar_sites (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (htail : 6400*(2048+1) ≤ n) (c : OldRows.Edge (OldRetainedInc (n := n) (by omega)) → ℝ)
    (name : Fin q ≃ OldRows.Name (OldRetainedInc (n := n) (by omega)) O)
    (F : Fin q → M → ℝ) (hF : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i))
    (G : OldRows.Vertex (RetainedOldLineName n) (RetainedPlanePoint n) O → M → ℝ)
    (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i))
    (hcor : ∀ x, Module.finrank ℝ (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x)).ker ≤ 1)
    (hformal : ∀ x w, (∑ i, w i • intrinsicScalarSquare (I := I) (F i) x) = 0 →
      (∀ i ∉ range (oldPointSlot name), w i = 0) → (combination (fun i => OldRows.formalRow c (name i)) w).rank ≤ 2)
    (hshort : ∀ x u v, u ≠ 0 → supportCard u ≤ 3 → (∑ i, u i • intrinsicScalarFirst (I := I) (G i) x) = 0 →
      v ≠ 0 → supportCard v ≤ 3 → (∑ i, v i • intrinsicScalarFirst (I := I) (G i) x) = 0 → ∃ a : ℝ, a ≠ 0 ∧ v = a • u)
    (receiver : Fin q → Fin 2) (disabled : Fin 2 → Set M) (hD : ∀ a, IsClosed (disabled a))
    (hdis : ∀ a b, a ≠ b → Disjoint (disabled a) (disabled b))
    (funding : Fin 2 → Set (Fin q)) (hpoint : ∀ a, Disjoint (funding a) (range (oldPointSlot name)))
    (hpay : ∀ a i, i ∈ funding a → receiver i ≠ a)
    (hcomp : ∀ a x, x ∈ disabled a → LinearIndependent ℝ (fun i : {j : Fin q // j ∉ funding a} => intrinsicScalarSquare (I := I) (F i.val) x))
    (hcolored : HasColoredMaterialSites q (siteColorBound (2^retainedPlaneExponent n+1)) (intrinsicSquareLoss (I := I) F)) :
    let fb : RetainedOldLineName n := .inl ⟨0,by omega⟩
    let tag (s : RetainedSite n q) := boundedOldTag fb (name (upperSiteLabel s))
    let r := inverseShifts (O := O) c
    let P := fun x => fiberGram (fun i => atlasFirstSection A b (G i) x)
    let Z := intrinsicSquareLoss (I := I) F
    let Vf := fun l => regularRegion r P (fun j => j.1 ≠ l)
    ∃ S₀ : Set (RetainedSite n q → M → ℝ), ∃ L₀ : Set (RetainedOldLineName n → M → ℝ), S₀.Countable ∧ L₀.Countable ∧
      ∃ core allowed : RetainedSite n q → Set M, ∃ η : ℝ, 0 < η ∧
      (∀ s, IsCompact (core s) ∧ IsOpen (allowed s) ∧ core s ⊆ Z ∩ allowed s ∧
        Disjoint (allowed s) (disabled (receiver (upperSiteLabel s)))) ∧
      (∀ s t, s ≠ t → upperSiteColor s = upperSiteColor t → Disjoint (core s) (core t)) ∧
      (∀ x ∈ Z, ∃ s : RetainedSite n q, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Z ∩ U ⊆ core s) ∧
      (∀ s x, x ∈ core s → ∀ w : Fin q → ℝ, (∀ i, |w i| ≤ 1) → (∃ j, |w j| = 1) →
        (∑ i, w i • intrinsicScalarSquare (I := I) (F i) x) = 0 → η ≤ |w (upperSiteLabel s)|) ∧
      ∃ f ∈ L₀, ∃ sf ∈ L₀, ∃ donor ∈ S₀, ∃ sw ∈ S₀,
        OldMaskLayout I (retainedPointStar (n := n) (by omega)) tag core allowed (criticalLine r P) Vf
          (retainedOldMaskLoss n) f sf donor sw := by
  let Y := EuclideanSpace ℝ (AtlasDirection A n × AtlasDirection A n)
  let D := EuclideanSpace ℝ (AtlasDirection A n)
  let held (x : M) (i : Fin q) : Bundle.Trivial M Y x := atlasSquareSection A b (F i) x
  let firsts (x : M) (i : OldRows.Vertex (RetainedOldLineName n) (RetainedPlanePoint n) O) : Bundle.Trivial M D x :=
    atlasFirstSection A b (G i) x
  have hh i : Continuous (fun x => TotalSpace.mk' Y x (held x i)) :=
    (Bundle.Trivial.homeomorphProd M Y).symm.continuous.comp
      (continuous_id.prodMk (atlasSquareSection_continuous A b (F i) (hF i)))
  have hg i : Continuous (fun x => TotalSpace.mk' D x (firsts x i)) :=
    (Bundle.Trivial.homeomorphProd M D).symm.continuous.comp
      (continuous_id.prodMk (atlasFirstSection_continuous A b (G i) (hG i)))
  have hker x : (Fintype.linearCombination ℝ (held x)).ker =
      (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x)).ker := by
    ext w
    simpa only [LinearMap.mem_ker,Fintype.linearCombination_apply] using atlasSquareSection_relation A b F hF x w
  have hsub (a : Fin 2) (x : M) (hx : x ∈ disabled a) :
      LinearIndependent ℝ (fun i : {j : Fin q // j ∉ funding a} => held x i.val) := by
    let rows (i : {j : Fin q // j ∉ funding a}) : M → ℝ := F i.val
    have hrows (i) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (rows i) := hF i.val
    exact (atlasSquareSection_linearIndependent A b rows hrows x).mpr (hcomp a x hx)
  have hZ : materialLoss held = intrinsicSquareLoss (I := I) F := atlasSquareSection_loss A b F hF
  have heldCorank (x : M) : Module.finrank ℝ (Fintype.linearCombination ℝ (held x)).ker ≤ 1 := by
    rw [hker]
    exact hcor x
  have heldFormal (x : M) (w : Fin q → ℝ) (hz : (∑ i, w i • held x i) = 0)
      (hp : ∀ i ∉ range (oldPointSlot name), w i = 0) :
      (combination (fun i => OldRows.formalRow c (name i)) w).rank ≤ 2 :=
    hformal x w ((atlasSquareSection_relation A b F hF x w).mp hz) hp
  have heldShort (x : M) (u v : OldRows.Vertex (RetainedOldLineName n) (RetainedPlanePoint n) O → ℝ)
      (hu : u ≠ 0) (hus : supportCard u ≤ 3) (huk : (∑ i, u i • firsts x i) = 0)
      (hv : v ≠ 0) (hvs : supportCard v ≤ 3) (hvk : (∑ i, v i • firsts x i) = 0) :
      ∃ a : ℝ, a ≠ 0 ∧ v = a • u :=
    hshort x u v hu hus ((atlasFirstSection_relation A b G hG x u).mp huk)
      hv hvs ((atlasFirstSection_relation A b G hG x v).mp hvk)
  have heldColored : HasColoredMaterialSites q (siteColorBound (2^retainedPlaneExponent n+1)) (materialLoss held) :=
    hZ.symm ▸ hcolored
  have selected := exists_installed_retained_sites (O := O) (E := E) (H := H) (M := M) (S := Y) (B := D)
    (n := n) (q := q) (W := Bundle.Trivial M Y) (D := Bundle.Trivial M D) I htail c name held firsts
    hh hg heldCorank heldFormal heldShort receiver disabled hD hdis funding hpoint hpay hsub heldColored
  obtain ⟨S₀,L₀,hS,hL,K,U,η,hη,hKU,hsep,hcov,hfloor,rest⟩ := selected
  intro fb tag r P Z Vf
  refine ⟨S₀,L₀,hS,hL,K,U,η,hη,?_,hsep,?_,?_,rest⟩
  · simpa only [Z,←hZ] using hKU
  · simpa only [Z,←hZ] using hcov
  · intro s x hx w hbox hm hrel
    exact hfloor s x hx w ⟨hbox,hm,(atlasSquareSection_relation A b F hF x w).mpr hrel⟩

end TrueSites

#print axioms atlasSquareSection_relation
#print axioms exists_intrinsic_scalar_sites

end CriticalEmbedding.Coefficients
