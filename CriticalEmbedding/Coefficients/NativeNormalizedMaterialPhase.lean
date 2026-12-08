import CriticalEmbedding.NewBatch06.PhysicalRootWindow

/-! Continue an already opened physical root across the material mark.
Both quadratic forms are evaluated in the original normalized right chart. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Filter Set Module CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open scoped Classical Topology ContDiff ComplexOrder ComplexConjugate BigOperators Matrix.Norms.Elementwise

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι] [DecidableEq ι]
local notation "Cols" => Matrix ι (Fin 2) ℂ

/-- The normalized right coordinate of two successive openings. -/
def originalRightParameter (s a : ℂ) : ℂ := (s+a)/(1+a*conj s)

/-- The scalar in the two successive charts is the same on the position
and fast columns. -/
theorem original_nested_right_columns (U : Cols) (s a : ℂ) (hs : 1+a*conj s≠0) :
    rightChartColumns (rightChartColumns U s) a=(1+a*conj s) • rightChartColumns U (originalRightParameter s a) := by
  ext i j
  change U i j+s*conj (U i j)+a*conj (U i j+s*conj (U i j))=
    (1+a*conj s)*(U i j+((s+a)/(1+a*conj s))*conj (U i j))
  simp [map_add,map_mul] <;> field_simp [hs] <;> ring

private theorem smooth_right_chart (M : X → Cols) (g : X → ℂ) {x : X}
    (sm : ContDiffAt ℝ ∞ M x) (sg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun w => rightChartColumns (M w) (g w)) x := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  have v := contDiffAt_pi.mp (contDiffAt_pi.mp sm i) j
  exact v.add (sg.mul (Complex.conjCLE.contDiff.contDiffAt.comp x v))

private def realImaginaryTable (U : Cols) : (Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ :=
  Fintype.linearCombination ℝ ![U.map Complex.re,U.map Complex.im]

private theorem realImaginaryTable_columns (U : Cols) :
    physicalRightColumns (realImaginaryTable U) (fun i => Pi.single i (1:ℝ))=U := by
  unfold physicalRightColumns
  simp only [realImaginaryTable,Fintype.linearCombination_apply_single,one_smul] <;> rfl

private theorem smooth_recentered_table (M : X → Cols) (s : X → ℂ) {x : X}
    (sm : ContDiffAt ℝ ∞ M x) (ss : ContDiffAt ℝ ∞ s x) (v : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => realImaginaryTable (rightChartColumns (M y) (s y)) (Pi.single v 1)) x := by
  let U (y : X) := rightChartColumns (M y) (s y)
  have hu := smooth_right_chart M s sm ss
  have hr : ContDiffAt ℝ ∞ (fun y => (U y).map Complex.re) x :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      Complex.reCLM.contDiff.contDiffAt.comp x (contDiffAt_pi.mp (contDiffAt_pi.mp hu i) j)
  have hi : ContDiffAt ℝ ∞ (fun y => (U y).map Complex.im) x :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      Complex.imCLM.contDiff.contDiffAt.comp x (contDiffAt_pi.mp (contDiffAt_pi.mp hu i) j)
  change ContDiffAt ℝ ∞ (fun y => realImaginaryTable (U y) (Pi.single v 1)) x
  have re (y : X) : realImaginaryTable (U y) (Pi.single (0:Fin 2) 1)=(U y).map Complex.re := by
    simp only [realImaginaryTable,Fintype.linearCombination_apply_single,one_smul] <;> rfl
  have im (y : X) : realImaginaryTable (U y) (Pi.single (1:Fin 2) 1)=(U y).map Complex.im := by
    simp only [realImaginaryTable,Fintype.linearCombination_apply_single,one_smul] <;> rfl
  fin_cases v
  · change ContDiffAt ℝ ∞ (fun y => realImaginaryTable (U y) (Pi.single (0:Fin 2) 1)) x
    simpa only [re] using hr
  · change ContDiffAt ℝ ∞ (fun y => realImaginaryTable (U y) (Pi.single (1:Fin 2) 1)) x
    simpa only [im] using hi

/-- The new physical phase interpolates the unscaled columns in the original
right chart. Its spectral values refer to those normalized columns. -/
def OriginalMaterialPhaseAt (P F : X → Cols) (θ : X → ℂ) (H : X → Matrix ι ι ℂ) (x : X) : Prop :=
  let U (y : X) := rightChartColumns (P y) (θ y)
  let V (y : X) := rightChartColumns (F y) (θ y)
  let Z (y : X) := sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
  let pos (y : X) := spectralPlus (gramCross (Z y)) (gramDet (Z y))
  let neg (y : X) := spectralMinus (gramCross (Z y)) (gramDet (Z y))
  ContDiffAt ℝ ∞ θ x ∧ ‖θ x‖<1 ∧ ContDiffAt ℝ ∞ U x ∧ ContDiffAt ℝ ∞ V x ∧
    ContDiffAt ℝ ∞ H x ∧ (H x).transpose=H x ∧ H x*U x=V x ∧ (phaseImaginaryWeight (H x)).PosDef ∧
    phaseCompatibilityMatrix (U x) (V x)=0 ∧ LinearIndependent ℂ (U x).col ∧
    (phaseRowGram (U x) (V x)).PosDef ∧ twoColumnGram (Z x)=phaseRowGram (U x) (V x) ∧
    0 < pos x ∧ neg x<0 ∧ (pos x:ℂ)∈spectrum ℂ (twoColumnOperator (Z x)) ∧
    (neg x:ℂ)∈spectrum ℂ (twoColumnOperator (Z x)) ∧
    ContDiffAt ℝ ∞ pos x ∧ ContDiffAt ℝ ∞ neg x ∧ ContDiffAt ℝ ∞ (fun y => pos y/|neg y|) x

/-- Start from the actual nonzero or zero reference-chart coordinate. Correct
it by the local root equation and divide both column matrices by exactly the
same nonzero complex scalar before computing their spectrum. -/
theorem original_material_phase_graph (P F : X → Cols) (s : X → ℂ) (x₀ : X)
    (smooth : ∀ᶠ x in 𝓝 x₀,ContDiffAt ℝ ∞ P x ∧ ContDiffAt ℝ ∞ F x ∧ ContDiffAt ℝ ∞ s x)
    (small : ‖s x₀‖<1)
    (center : let U := rightChartColumns (P x₀) (s x₀)
      let V := rightChartColumns (F x₀) (s x₀)
      phaseCompatibilityMatrix U V=0 ∧ (phaseRowGram U V).PosDef ∧ (phaseRowGram U V 0 1).im≠0) :
    ∃ (a θ : X → ℂ) (H : X → Matrix ι ι ℂ),a x₀=0 ∧ θ x₀=s x₀ ∧
      (∀ᶠ y in 𝓝 x₀,1+a y*conj (s y)≠0 ∧ θ y=originalRightParameter (s y) (a y) ∧
        OriginalMaterialPhaseAt P F θ H y) ∧
      ∀ᶠ w in 𝓝 (x₀,(0:ℂ)),physicalCompatibilityCurve (rightChartColumns (P w.1) (s w.1))
        (rightChartColumns (F w.1) (s w.1)) w.2=0 ↔ a w.1=w.2 := by
  let A (x : X) := rightChartColumns (P x) (s x)
  let B (x : X) := rightChartColumns (F x) (s x)
  let b : Fin 2 → Fin 2 → ℝ := fun i => Pi.single i 1
  have smP (i : Fin 2) := smooth.mono fun x h => smooth_recentered_table P s h.1 h.2.2 i
  have smF (i : Fin 2) := smooth.mono fun x h => smooth_recentered_table F s h.2.1 h.2.2 i
  have zero : phaseCompatibilityMatrix (A x₀) (B x₀) 0 1=0 :=
    congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ => T 0 1) center.1
  obtain ⟨a,H,ha,regular,graph⟩ := exists_nearby_physical_root_spectrum
    (fun x => realImaginaryTable (A x)) (fun x => realImaginaryTable (B x)) b x₀ smP smF
    (by simpa only [b,realImaginaryTable_columns] using zero)
    (by simpa only [b,realImaginaryTable_columns] using center.2.2)
    (by simpa only [b,realImaginaryTable_columns] using center.2.1)
  simp only [b,realImaginaryTable_columns] at regular graph
  let c (x : X) := 1+a x*conj (s x)
  let θ (x : X) := originalRightParameter (s x) (a x)
  let U (x : X) := rightChartColumns (P x) (θ x)
  let V (x : X) := rightChartColumns (F x) (θ x)
  have c₀ : c x₀=1 := by simp [c,ha]
  have θ₀ : θ x₀=s x₀ := by simp [θ,originalRightParameter,ha]
  have smoothC : ∀ᶠ x in 𝓝 x₀,ContDiffAt ℝ ∞ c x := by
    filter_upwards [regular,smooth] with x hw hs
    exact contDiffAt_const.add (hw.1.mul (Complex.conjCLE.contDiff.contDiffAt.comp x hs.2.2))
  have centerC : c x₀≠0 := by rw [c₀]; exact one_ne_zero
  have nonzero : ∀ᶠ x in 𝓝 x₀,c x≠0 :=
    smoothC.self_of_nhds.continuousAt.eventually (isOpen_ne.mem_nhds centerC)
  have smoothRows : ∀ᶠ x in 𝓝 x₀,ContDiffAt ℝ ∞ θ x ∧ ContDiffAt ℝ ∞ U x ∧ ContDiffAt ℝ ∞ V x := by
    filter_upwards [regular,smooth,smoothC,nonzero] with x hw hs hC hne
    have st : ContDiffAt ℝ ∞ θ x := by
      change ContDiffAt ℝ ∞ (fun y => (s y+a y)/c y) x
      simpa only [div_eq_mul_inv] using! (hs.2.2.add hw.1).mul (hC.fun_inv hne)
    exact ⟨st,smooth_right_chart P θ hs.1 st,smooth_right_chart F θ hs.2.1 st⟩
  have centerNorm : ‖θ x₀‖<1 := by rwa [θ₀]
  have radius : ∀ᶠ x in 𝓝 x₀,‖θ x‖<1 :=
    smoothRows.self_of_nhds.1.continuousAt.norm.eventually (Iio_mem_nhds centerNorm)
  have interpolates : ∀ᶠ x in 𝓝 x₀,(H x).transpose=H x ∧ H x*U x=V x ∧
      (phaseImaginaryWeight (H x)).PosDef := by
    filter_upwards [regular,nonzero] with x hw hne
    obtain ⟨_,_,_,_,_,_,sym,eq,positive,_⟩ := hw
    change H x*rightChartColumns (rightChartColumns (P x) (s x)) (a x)=
      rightChartColumns (rightChartColumns (F x) (s x)) (a x) at eq
    rw [original_nested_right_columns _ _ _ hne,original_nested_right_columns _ _ _ hne,
      Matrix.mul_smul] at eq
    have unscaled := congrArg (fun Q : Cols => (c x)⁻¹ • Q) eq
    change (c x)⁻¹ • (c x • (H x * U x))=(c x)⁻¹ • (c x • V x) at unscaled
    exact ⟨sym,by simpa only [smul_smul,inv_mul_cancel₀ hne,one_smul] using unscaled,positive⟩
  have gram₀ : (phaseRowGram (U x₀) (V x₀)).PosDef := by
    simpa only [U,V,θ₀] using center.2.1
  have ind := eventually_independent_columns_and_positive_phaseRowGram U V H x₀
    smoothRows.self_of_nhds.2.1.continuousAt gram₀ interpolates
  have phases : ∀ᶠ x in 𝓝 x₀,(H x).transpose=H x ∧ H x*U x=V x ∧
      (phaseImaginaryWeight (H x)).PosSemidef := interpolates.mono fun _ h => ⟨h.1,h.2.1,h.2.2.posSemidef⟩
  refine ⟨a,θ,H,ha,θ₀,?_,graph⟩
  filter_upwards [regular,smoothRows,radius,nonzero,interpolates,ind,phases.eventually_nhds] with x hw sr hr hc hg hi hh
  let Z := sqrtWeightedColumns (phaseImaginaryWeight (H x)) (U x)
  have grams := sqrtWeightedColumns_gram_eq_phaseRowGram (H x) (U x) (V x) hg.1 hg.2.1 hg.2.2.posSemidef
  have pd : (twoColumnGram Z).PosDef := grams.symm ▸ hi.2
  have detpos := gramDet_pos_of_posDef Z pd
  have detE : gramDet Z=(phaseRowGram (U x) (V x)).det.re :=
    congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ => T.det.re) grams
  obtain ⟨pos,neg,ps,ms,_⟩ := signed_gram_eigenvalues Z pd
  have reg := contDiffAt_physical_signed_spectrum_and_ratio U V H x sr.2.1 sr.2.2 hh (detE ▸ detpos)
  exact ⟨hc,rfl,sr.1,hr,sr.2.1,sr.2.2,hw.2.2.2.2.2.1,hg.1,hg.2.1,hg.2.2,
    isotropic_of_symmetric_phase (H x) (U x) (V x) hg.1 hg.2.1,hi.1,hi.2,grams,pos,neg,ps,ms,reg⟩

section MaterialTime
variable {Pₘ : Type*} [NormedAddCommGroup Pₘ] [NormedSpace ℝ Pₘ]
local notation "Domain" => Pₘ×ℝ

/-- At a previously attained positive opening the same reference root and both
signed eigenvalues are recovered along the entire old time germ. Only the
Gram matrix on the two actual columns is needed to identify the eigenvalues. -/
theorem original_material_spectral_germ
    (P F : Domain → Cols) (s : ℝ → ℂ) (H₀ : ℝ → Matrix ι ι ℂ) (c : Pₘ) (t₀ : ℝ)
    (smooth : ∀ᶠ y in 𝓝 (c,t₀),ContDiffAt ℝ ∞ P y ∧ ContDiffAt ℝ ∞ F y)
    (ss : ∀ᶠ t in 𝓝 t₀,ContDiffAt ℝ ∞ s t)
    (small : ‖s t₀‖<1)
    (old : ∀ᶠ t in 𝓝 t₀,
      let U := rightChartColumns (P (c,t)) (s t)
      let V := rightChartColumns (F (c,t)) (s t)
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H₀ t)) U
      phaseCompatibilityMatrix U V=0 ∧ (phaseRowGram U V).PosDef ∧ twoColumnGram Z=phaseRowGram U V)
    (irr : let U := rightChartColumns (P (c,t₀)) (s t₀)
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H₀ t₀)) U
      Irrational (spectralRatio (gramCross Z) (gramDet Z))) :
    ∃ (θ : Domain → ℂ) (H : Domain → Matrix ι ι ℂ),
      (∀ᶠ y in 𝓝 (c,t₀),OriginalMaterialPhaseAt P F θ H y) ∧
      ∀ᶠ t in 𝓝 t₀,
        let U := rightChartColumns (P (c,t)) (θ (c,t))
        let oldU := rightChartColumns (P (c,t)) (s t)
        let Z := sqrtWeightedColumns (phaseImaginaryWeight (H (c,t))) U
        let oldZ := sqrtWeightedColumns (phaseImaginaryWeight (H₀ t)) oldU
        θ (c,t)=s t ∧ twoColumnGram Z=twoColumnGram oldZ ∧
          spectralPlus (gramCross Z) (gramDet Z)=spectralPlus (gramCross oldZ) (gramDet oldZ) ∧
          spectralMinus (gramCross Z) (gramDet Z)=spectralMinus (gramCross oldZ) (gramDet oldZ) ∧
          spectralRatio (gramCross Z) (gramDet Z)=spectralRatio (gramCross oldZ) (gramDet oldZ) := by
  let S (y : Domain) := s y.2
  let U (y : Domain) := rightChartColumns (P y) (S y)
  let V (y : Domain) := rightChartColumns (F y) (S y)
  let Z (t : ℝ) := sqrtWeightedColumns (phaseImaginaryWeight (H₀ t)) (U (c,t))
  have base := old.self_of_nhds
  have gram : twoColumnGram (Z t₀)=phaseRowGram (U (c,t₀)) (V (c,t₀)) := base.2.2
  have cross : gramCross (Z t₀)=(phaseRowGram (U (c,t₀)) (V (c,t₀)) 0 1).im :=
    congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ => (T 0 1).im) gram
  have pd : (twoColumnGram (Z t₀)).PosDef := gram.symm ▸ base.2.1
  have nonzero : (phaseRowGram (U (c,t₀)) (V (c,t₀)) 0 1).im≠0 := by
    intro hz
    have one := (congrArg (fun x => spectralRatio x (gramDet (Z t₀))) (cross.trans hz)).trans
      (spectralRatio_zero (gramDet_pos_of_posDef (Z t₀) pd))
    exact not_irrational_one (one ▸ irr)
  have reg : ∀ᶠ y in 𝓝 (c,t₀),ContDiffAt ℝ ∞ P y ∧ ContDiffAt ℝ ∞ F y ∧ ContDiffAt ℝ ∞ S y := by
    have times : ∀ᶠ y : Domain in 𝓝 (c,t₀),ContDiffAt ℝ ∞ s y.2 := continuousAt_snd.tendsto.eventually ss
    filter_upwards [smooth,times] with y h ht
    exact ⟨h.1,h.2,ht.comp y contDiffAt_snd⟩
  obtain ⟨a,θ,H,_,_,near,graph⟩ := original_material_phase_graph P F S (c,t₀) reg small
    ⟨base.1,base.2.1,nonzero⟩
  let includeTime (t : ℝ) : Domain := (c,t)
  have ct : Continuous includeTime := continuous_const.prodMk continuous_id
  have cg : Continuous (fun t : ℝ => (includeTime t,(0:ℂ))) := ct.prodMk continuous_const
  refine ⟨θ,H,near.mono fun y h => h.2.2,?_⟩
  filter_upwards [old,cg.continuousAt.tendsto.eventually graph,ct.continuousAt.tendsto.eventually near] with t reference root here
  have zero : physicalCompatibilityCurve (U (c,t)) (V (c,t)) 0=0 := by
    have compat : phaseCompatibilityMatrix (U (c,t)) (V (c,t))=0 := reference.1
    have value := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ => T 0 1) compat
    change phaseCompatibilityMatrix (U (c,t)) (V (c,t)) 0 1=0 at value
    simpa only [physicalCompatibilityCurve,rightChartColumns,zero_smul,add_zero,phaseCompatibilityMatrix] using value
  have a₀ : a (c,t)=0 := root.mp zero
  have coord : θ (c,t)=originalRightParameter (s t) (a (c,t)) := here.2.1
  have same : θ (c,t)=s t := by simpa only [originalRightParameter,a₀,add_zero,zero_mul,div_one] using coord
  have newGram := here.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hG,_⟩ := newGram
  let current := sqrtWeightedColumns (phaseImaginaryWeight (H (c,t))) (rightChartColumns (P (c,t)) (θ (c,t)))
  have eq : twoColumnGram current=twoColumnGram (Z t) := by
    calc
      twoColumnGram current =
        phaseRowGram (rightChartColumns (P (c,t)) (θ (c,t))) (rightChartColumns (F (c,t)) (θ (c,t))) := hG
      _ = phaseRowGram (U (c,t)) (V (c,t)) := by simp only [U,V,S,same]
      _ = twoColumnGram (Z t) := reference.2.2.symm
  have cov (A B : Matrix (Fin 2) (Fin 2) ℂ) (h : A=B) : (A 0 1).im=(B 0 1).im ∧ A.det.re=B.det.re := by
    subst B
    exact ⟨rfl,rfl⟩
  obtain ⟨cr,dt⟩ := cov _ _ eq
  exact ⟨same,eq,congrArg₂ spectralPlus cr dt,congrArg₂ spectralMinus cr dt,congrArg₂ spectralRatio cr dt⟩

end MaterialTime

#print axioms original_nested_right_columns
#print axioms original_material_phase_graph
#print axioms original_material_spectral_germ

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
