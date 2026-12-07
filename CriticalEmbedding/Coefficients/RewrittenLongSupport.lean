import CriticalEmbedding.Coefficients.RewrittenFundedSections

/-! Long relations among the actual globally rewritten scalars. Both
additional terms use their own supply and a fixed smooth cutoff. All
their value/first contributions factor through the complement of the
genuine ordinary inputs, even on the cutoff boundary. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.LargeSupport Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {A L I₀ Q T U V M E H : Type*} [Fintype A] [Fintype L] [Fintype I₀] [Fintype Q] [Fintype T]
  [Fintype U] [Fintype V] {inc : L → A → Prop} [Fintype (Edge inc)] {m n p f : ℕ}

def supplyOf : FullName (Name inc I₀) Q T → Option (SupplyName inc Q T)
  | .inl (.inr (.inl e)) => some (.inl e)
  | .inr z => some (.inr z)
  | _ => none

def extraPotential (ρ : L → M → ℝ) (θ : Fin 2 → M → ℝ) (sup : SupplyName inc Q T → M → ℝ) :
    Option (SupplyName inc Q T) → M → ℝ
  | none => 0
  | some s => slotCutoff ρ θ s * sup s

theorem scalar_eq_base_add_extra (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (G : FundingVertex L A I₀ Q T m → M → ℝ) (ρ : L → M → ℝ) (θ : Fin 2 → M → ℝ)
    (sup : SupplyName inc Q T → M → ℝ) (j : FullName (Name inc I₀) Q T) :
    scalar layout c G ρ (fun e => sup (.inl e)) θ (fun a j => sup (.inr (a,j))) j =
      linearMaterialPotential (tableFirst layout (fun _ => True) (old c) (fallback c) j) G +
        extraPotential ρ θ sup (supplyOf j) := by
  rcases j with (a | (e | i)) | ⟨a,j⟩
  · rw [template_old_eq]
    simp [scalar,supplyOf,extraPotential,rewrittenFundedScalar]
  · rw [template_old_eq]
    rfl
  · rw [template_old_eq]
    simp [scalar,supplyOf,extraPotential,rewrittenFundedScalar]
  · rw [template_enabled_eq _ _ _ _ _ _ trivial]
    rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

def extraJet {S : Type*} (b : Module.Basis (Fin n) ℝ E) (κ : S → E → ℝ) (x : E)
    (z : S → ℝ × (E →L[ℝ] ℝ)) : Option S → Fin n → ℝ
  | none => 0
  | some s => fun k => κ s x * (z s).2 (b k) + (z s).1 * fderiv ℝ (κ s) x (b k)

theorem extraJet_smooth {S N J : Type*} [Fintype S] [Fintype N] [Fintype J]
    (b : Module.Basis (Fin n) ℝ E) (W : Set E) (hW : IsOpen W)
    (κ : S → E → ℝ) (hk : ∀ s, ContDiffOn ℝ ∞ (κ s) W)
    (ord : J ↪ N) (pick : S → {j : N // j ∉ range ord}) (s : Option S) :
    ContDiffOn ℝ ∞ (fun z : E × Companion ord E =>
      extraJet b κ z.1 (fun i => (z.2.1 (pick i).val,z.2.2 (pick i))) s) (W ×ˢ univ) := by
  cases s with
  | none => exact contDiff_const.contDiffOn
  | some i =>
    apply contDiffOn_pi.mpr
    intro k
    let X := E × Companion ord E
    let zval := (contDiff_apply ℝ _ (pick i).val).comp (contDiff_fst.comp (contDiff_snd : ContDiff ℝ ∞ (@Prod.snd E (Companion ord E))))
    let zfirst := (contDiff_apply ℝ _ (pick i)).comp (contDiff_snd.comp (contDiff_snd : ContDiff ℝ ∞ (@Prod.snd E (Companion ord E))))
    have hc := (hk i).comp contDiff_fst.contDiffOn (fun z (hz : z ∈ W ×ˢ (univ : Set (Companion ord E))) => hz.1)
    have hκd : ContDiffOn ℝ ∞ (fderiv ℝ (κ i)) W := (hk i).fderiv_of_isOpen hW (by simp)
    have hd := hκd.comp contDiff_fst.contDiffOn
      (fun z (hz : z ∈ W ×ˢ (univ : Set (Companion ord E))) => hz.1)
    let ev := ContinuousLinearMap.apply ℝ ℝ (b k)
    exact (hc.mul (ev.contDiff.comp zfirst).contDiffOn).add (zval.contDiffOn.mul (ev.contDiff.comp_contDiffOn hd))

theorem extraJet_exact {S : Type*} (b : Module.Basis (Fin n) ℝ E)
    (κ sup : S → M → ℝ) (hκ : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (κ s)) (hs : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (sup s))
    (center : M) (x : E) (hx : x ∈ (extChartAt I center).target) (s : Option S) :
    let e := extChartAt I center
    let F := fun z => Option.elim s (0 : ℝ) (fun i => κ i z * sup i z)
    ∀ i, extraJet b (fun j => κ j ∘ e.symm) x
      (fun j => (sup j (e.symm x),fderiv ℝ (sup j ∘ e.symm) x)) s i = fderiv ℝ (F ∘ e.symm) x (b i) := by
  intro e F i
  cases s with
  | none => simp [F,extraJet,Function.comp_def]
  | some s =>
    have diff (g : M → ℝ) (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g) : DifferentiableAt ℝ (g ∘ e.symm) x :=
      (((hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm center)).contDiffOn).contDiffAt
        ((isOpen_extChartAt_target (I := I) center).mem_nhds hx)).differentiableAt (by simp)
    change _ = fderiv ℝ (fun x => (κ s ∘ e.symm) x * (sup s ∘ e.symm) x) x (b i)
    rw [fderiv_fun_mul (diff _ (hκ s)) (diff _ (hs s))]
    simp [extraJet,smul_eq_mul,add_comm]

def supplyOutside (pos : 0 < n) (name : Fin (f+1) ≃ FullPositions n pos I₀) (s : Supplies pos) :
    {j : Original n I₀ V U ⊕ Supplies pos // j ∉ range (ordinaryPhysicalNames name Function.Embedding.inl)} :=
  ⟨.inr s,by rintro ⟨u,h⟩; cases h⟩

/-- The complete physical family on a material chart adds only firsts
and values of supplementary raw names, at all old-edge and paid
positions and nowhere else. -/
def rewrittenFamily (pos : 0 < n) (b : Module.Basis (Fin n) ℝ E) (center : M)
    (num : CharacterNumbers n U V (Bank n)) (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (κ : Supplies pos → M → ℝ) (hk : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (κ i)) :
    NamedMaterialFamily n (f+1) 0 0 E (Original n I₀ V U ⊕ Supplies pos) E :=
  let chart := extChartAt I center
  let B := fundedBaselineFamily b Function.Embedding.inl (fun j => num (.inr (.inr j))) (fun i j => num (.inl (i,j)))
    (fun i j => num (.inr (.inl (i,j)))) layout (fun _ => True) c name chart.target (isOpen_extChartAt_target (I := I) center)
  let ord := ordinaryPhysicalNames name (Function.Embedding.inl : Original n I₀ V U ↪ _)
  let pick := supplyOutside (V := V) (U := U) pos name
  {B with
    other := fun z i => B.other z i + extraJet b (fun j => κ j ∘ chart.symm) z.1
      (fun j => (z.2.1 (pick j).val,z.2.2 (pick j))) (supplyOf (name i.val))
    otherSmooth := by
      apply contDiffOn_pi.mpr
      intro i
      exact ((contDiff_apply ℝ _ i).comp_contDiffOn B.otherSmooth).add (extraJet_smooth b chart.target
        (isOpen_extChartAt_target (I := I) center) _ (fun s => ((hk s).comp_contMDiffOn
          (contMDiffOn_extChartAt_symm center)).contDiffOn) ord pick (supplyOf (name i.val)))}

theorem rewrittenFamily_firsts (pos : 0 < n) (b : Module.Basis (Fin n) ℝ E) (center : M)
    (num : CharacterNumbers n U V (Bank n)) (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (κ : Supplies pos → M → ℝ) (hk : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (κ i)) (x : E) (z : ScalarJets (Original n I₀ V U ⊕ Supplies pos) E) :
    let e := extChartAt I center
    let H := fundedFirstReadout b Function.Embedding.inl (fun j => num (.inr (.inr j))) (fun i j => num (.inl (i,j)))
      (fun i j => num (.inr (.inl (i,j)))) layout (fun _ => True) c name z
    ∀ i, (rewrittenFamily pos b center num layout c name κ hk).firsts x z i =
      H i + extraJet b (fun s => κ s ∘ e.symm) x (fun s => z (.inr s)) (supplyOf (name i)) := by
  intro e H i
  let B := fundedBaselineFamily b (Function.Embedding.inl : Original n I₀ V U ↪ (Original n I₀ V U ⊕ Supplies pos))
    (fun j => num (.inr (.inr j))) (fun i j => num (.inl (i,j)))
    (fun i j => num (.inr (.inl (i,j)))) layout (fun _ => True) c name
    e.target (isOpen_extChartAt_target (I := I) center)
  let R := rewrittenFamily pos b center num layout c name κ hk
  have hb : B.firsts x z i = H i := congrFun (fundedBaselineFamily_firsts b Function.Embedding.inl
    (fun j => num (.inr (.inr j))) (fun i j => num (.inl (i,j)))
    (fun i j => num (.inr (.inl (i,j)))) layout (fun _ => True) c name
    e.target (isOpen_extChartAt_target (I := I) center) x z) i
  have selected (F : NamedMaterialFamily n (f+1) 0 0 E (Original n I₀ V U ⊕ Supplies pos) E)
      (hi : i∈F.unrelated) :
      F.firsts x z i = ordinaryRead F.basis F.names z ⟨i,hi⟩ := by
    unfold NamedMaterialFamily.firsts
    exact dif_pos hi
  have other (F : NamedMaterialFamily n (f+1) 0 0 E (Original n I₀ V U ⊕ Supplies pos) E)
      (hi : i∉F.unrelated) :
      F.firsts x z i = F.other (x,companionRead F.names z) ⟨i,hi⟩ := by
    unfold NamedMaterialFamily.firsts
    exact dif_neg hi
  by_cases hi : i ∈ ordinarySlots name
  · obtain ⟨a,_,hai⟩ := Finset.mem_map.mp hi
    have hn : name i = ordinaryName a := by rw [← hai]; exact name.apply_symm_apply _
    have no : supplyOf (name i) = none := by rw [hn]; rfl
    rw [no]
    change R.firsts x z i = H i + 0
    rw [add_zero,selected R hi]
    exact (selected B hi).symm.trans hb
  · change R.firsts x z i = _
    rw [other R hi]
    exact congrArg (fun q => q + extraJet b (fun s => κ s ∘ e.symm) x
      (fun s => z (.inr s)) (supplyOf (name i))) ((other B hi).symm.trans hb)

/-- At a true affine jet the family just constructed is the differential
of the complete global row. No assertion about rank of the old frame
or absence of flag points is used. -/
theorem rewrittenFamily_chart_first (pos : 0 < n) (b : Module.Basis (Fin n) ℝ E) (center : M)
    (num : CharacterNumbers n U V (Bank n)) (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin p → ℝ) (x : E) (hx : x ∈ (extChartAt I center).target) :
    let κ := slotCutoff (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) ρ θ
    let hk (s : Supplies pos) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (κ s) := by cases s <;> first | exact hρ _ | exact hθ _
    let raw := affineGlobalField atlas f₀ (coords t)
    let G := characterPhysicalFields num (fun i => raw (.inl i))
    let F := scalar layout c G ρ (fun s => raw (.inr (.inl s))) θ (fun a j => raw (.inr (.inr (a,j))))
    let jet := markedAffineAtlasJets atlas coords f₀ center id (t,x)
    ∀ i k, (rewrittenFamily pos b center num layout c name κ hk).firsts x jet i k =
      fderiv ℝ (F (name i) ∘ (extChartAt I center).symm) x (b k) := by
  intro κ hk raw G F jet i k
  let e := extChartAt I center
  let sup (s : Supplies pos) := raw (.inr s)
  let atoms (j : Original n I₀ V U) := raw (.inl j)
  have hraw a : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw a) := (hf a).add (finiteJetField_contMDiff atlas (coords t) a)
  have hat a : ContMDiff I 𝓘(ℝ,ℝ) ∞ (atoms a) := hraw _
  have hG a : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G a) := linearMaterialPotential_smooth _ atoms hat
  let α := ordinaryRead b (Function.Embedding.inl : Original n I₀ V U ↪ _) jet
  let reg : Cells n V V U → ℝ := fun j => num (.inr (.inr j))
  let left : Matrix (OldLine n) V ℝ := fun i j => num (.inl (i,j))
  let right : Matrix (OldLine n) V ℝ := fun i j => num (.inr (.inl (i,j)))
  let oU : Matrix (OldLine n) U ℝ := fun i j => num (.inr (.inr (.inl (i,j))))
  let ml : Matrix (Bank n) V ℝ := fun i j => num (.inr (.inr (.inr (.inl (i,j)))))
  let mr : Matrix (Bank n) V ℝ := fun i j => num (.inr (.inr (.inr (.inr (i,j)))))
  let weights : Matrix (RegisteredNames (OldLine n) (Bank n) (Bank n) (Free n I₀)) (Original n I₀ V U) ℝ :=
    characterReadingMatrix (J := Free n I₀) num
  let P := frame reg left right α
  have hP (s : PhysicalVertices n I₀) : P k s = fderiv ℝ (G s ∘ e.symm) x (b k) := by
    have hmat := congrFun (congrFun (registerCoefficientMatrix_mul (n := n) left right oU ml mr α) (channel s)) k
    have hder := DFunLike.congr_fun (chart_first_sum (physicalWeights num s) atoms hat center hx) (b k)
    change registerSynthesis left right oU ml mr α (channel s) k = _
    refine hmat.symm.trans ?_
    change (weights * (Matrix.of α : Matrix (Original n I₀ V U) (Fin n) ℝ)) (channel s) k = fderiv ℝ (G s ∘ e.symm) x (b k)
    rw [show fderiv ℝ (G s ∘ e.symm) x (b k) = _ from hder]
    simp only [Matrix.mul_apply,Matrix.of_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] <;> rfl
  let a := tableFirst layout (fun _ => True) (old c) (fallback c) (name i)
  let base := linearMaterialPotential a G
  have hbase : fundedFirstReadout b Function.Embedding.inl reg left right layout (fun _ => True) c name jet i k =
      fderiv ℝ (base ∘ e.symm) x (b k) := by
    have row := congrFun (fundedFirstReadout_apply b Function.Embedding.inl reg left right layout
      (fun _ => True) c name jet i) k
    refine row.trans ?_
    have hd := DFunLike.congr_fun (chart_first_sum a G hG center hx) (b k)
    rw [show fderiv ℝ (base ∘ e.symm) x (b k) = _ from hd]
    change ∑ s, P k s * a s = _
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [hP,mul_comm]
  let s := supplyOf (name i)
  let extra := extraPotential ρ θ sup s
  have smoothExtra (o : Option (Supplies pos)) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (extraPotential ρ θ sup o) := by
    cases o with
    | none =>
      change ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0:ℝ))
      exact contMDiff_const
    | some j =>
      change ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun y => κ j y*sup j y)
      exact (hk j).mul (hraw (.inr j))
  have hex : ContMDiff I 𝓘(ℝ,ℝ) ∞ extra := smoothExtra s
  have hmore : extraJet b (fun j => κ j ∘ e.symm) x (fun j => jet (.inr j)) s k =
      fderiv ℝ (extra ∘ e.symm) x (b k) := by
    have hsup : (fun j : Supplies pos => jet (.inr j)) =
        fun j => (sup j (e.symm x),fderiv ℝ (sup j ∘ e.symm) x) := rfl
    have expand (o : Option (Supplies pos)) : extraPotential ρ θ sup o =
        fun y => Option.elim o (0:ℝ) (fun j => κ j y*sup j y) := by
      cases o <;> rfl
    rw [hsup,show extra = _ from expand s]
    exact extraJet_exact b κ sup hk (fun j => hraw (.inr j)) center x hx s k
  have diff (g : M → ℝ) (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g) : DifferentiableAt ℝ (g ∘ e.symm) x :=
    (((hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm center)).contDiffOn).contDiffAt
      ((isOpen_extChartAt_target (I := I) center).mem_nhds hx)).differentiableAt (by simp)
  have h := congrFun (rewrittenFamily_firsts pos b center num layout c name κ hk x jet i) k
  simp only [Pi.add_apply] at h
  refine h.trans ?_
  rw [hbase,hmore,show F (name i) = base + extra from scalar_eq_base_add_extra layout c G ρ θ sup (name i)]
  exact (DFunLike.congr_fun (fderiv_fun_add (diff base (linearMaterialPotential_smooth a G hG)) (diff extra hex)) (b k)).symm

/-- Long original-ordinary support cannot give a tensor relation in
the actual rewritten scalar list on any material chart, even when a
cutoff is transitioning. -/
theorem ae_rewritten_long (pos : 0 < n) (hn : 2 ≤ n) (hq : f+1 = (n-1).choose 2)
    (b : Module.Basis (Fin n) ℝ E) (num : CharacterNumbers n U V (Bank n))
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
      let raw := affineGlobalField atlas f₀ (coords t)
      let G := characterPhysicalFields num (fun i => raw (.inl i))
      let F := scalar layout c G ρ (fun s => raw (.inr (.inl s))) θ (fun a j => raw (.inr (.inr (a,j))))
      ∀ x : M, ∀ u, 3*n < unrelatedCount (ordinarySlots name) u →
        (∑ i, u i • intrinsicScalarSquare (I := I) (F (name i)) x) ≠ 0 := by
  let κ := slotCutoff (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) ρ θ
  have hk (s : Supplies pos) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (κ s) := by cases s <;> first | exact hρ _ | exact hθ _
  let Fam (z : atlas.centers) := rewrittenFamily pos b (z : M) num layout c name κ hk
  have hdim : Module.finrank ℝ E + f + 2*0 < (n+1).choose 2 := by
    have hd := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)
    have h' := physical_mark_dim_lt (p := 0) (m := 0) pos hq (by omega)
    rw [mark_finrank] at h'
    omega
  have each (z : atlas.centers) := (Fam z).ae_no_large_material_null atlas coords f₀ hf (z : M)
    (fun _ h => h) pos hdim
  filter_upwards [ae_all_iff.mpr each] with t ht
  intro raw G F x u hu hz
  obtain ⟨z,hx,_⟩ := atlas.covers x
  let e := extChartAt I (z : M)
  let y := e x
  let β := materialChartBasis b hx
  let jet := markedAffineAtlasJets atlas coords f₀ (z : M) id (t,y)
  have h := ht z y (e.map_source hx) u (by simpa [Fam,rewrittenFamily,fundedBaselineFamily] using hu) 0
  apply h
  have hraw i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff atlas (coords t) i)
  have hG i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) := linearMaterialPotential_smooth _ _ (fun j => hraw (.inl j))
  have hF j : ContMDiff I 𝓘(ℝ,ℝ) ∞ (F j) := by
    rcases j with (a | (s | i)) | ⟨a,j⟩
    · exact hG _
    · have hc : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun _ : M => c s) := contMDiff_const
      exact ((hG _).sub (hc.mul (hG _))).add ((hρ _).mul (hraw _))
    · exact hG _
    · exact (linearMaterialPotential_smooth _ _ (fun j => hG (.inr (a,j)))).add ((hθ _).mul (hraw _))
  have hfirst (i : Fin (f+1)) (k : Fin n) : (Fam z).firsts y jet i k =
      intrinsicScalarFirst (I := I) (F (name i)) x (β k) :=
    (rewrittenFamily_chart_first pos b (z : M) num layout c name ρ θ hρ hθ atlas coords f₀ hf t y (e.map_source hx) i k).trans
      (materialChartBasis_first b hx _ (hF _) k).symm
  change materialM1 ((Fam z).firsts y jet) _ _ _ u _ = 0
  have he : combination (fun i => Funded.covectorSquare ((Fam z).firsts y jet i)) u = 0 := by
    ext i j
    have hz' := congrArg (fun T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ => T (β i) (β j)) hz
    simp only [intrinsicScalarSquare,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,smul_eq_mul] at hz'
    simpa only [combination,Matrix.sum_apply,Matrix.smul_apply,Funded.covectorSquare,smul_eq_mul,hfirst,
      Matrix.of_apply,Matrix.zero_apply,LinearMap.zero_apply,mul_assoc] using hz'
  have empty (rows : Fin 0 → Matrix (Fin n) (Fin n) ℝ) (w : Fin 0 → ℝ) : combination rows w = 0 := by
    simp only [combination,Finset.univ_eq_empty,Finset.sum_empty]
  unfold materialM1
  calc
    _ = combination (fun i => Funded.covectorSquare ((Fam z).firsts y jet i)) u + 0 := by
      apply congrArg₂ (· + ·)
      · change combination _ (fun i => 1*u i) = _
        simp only [one_mul]
      · exact Finset.sum_eq_zero (fun a _ => empty _ _)
    _ = 0 := by rw [add_zero,he]

#print axioms ae_rewritten_long

end CriticalEmbedding.Coefficients.FlagStarRows
