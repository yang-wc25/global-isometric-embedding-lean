import CriticalEmbedding.Coefficients.RewrittenDetectorElection

/-! The two real master nuisances in the long-support test. The tangent
coordinates of each public character are read from the original basic
functions. Four arbitrary real entries for each public pair cover every
masked Hessian and every subsequently chosen code output at once. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.LargeSupport Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ U V M E H : Type*} [Fintype I₀] [Fintype U] [Fintype V] {n p q f : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- A bank has one ordered two-by-two block for each public group. -/
def publicEntries (n : ℕ) : Fin (4*count n) ≃ Fin (count n) × Fin 2 × Fin 2 :=
  Fintype.equivOfCardEq (by simp [Nat.mul_comm,Nat.mul_assoc])

def publicWeight (w : CharacterNumbers n U V (Bank n)) (a : Fin 2) (g : Fin (count n)) (u : Fin 2) (j : V) : ℝ :=
  if a = 0 then w (.inr (.inr (.inr (.inl (.inr (g,u),j)))))
  else w (.inr (.inr (.inr (.inr (.inr (g,u),j)))))

/-- Both true public potentials of a group, including their character
coefficients. Neither potential reads a private ordinary isolate. -/
theorem public_scalar (w : CharacterNumbers n U V (Bank n)) (raw : Original n I₀ V U → M → ℝ)
    (a : Fin 2) (g : Fin (count n)) (u : Fin 2) :
    characterPhysicalFields w raw (.inr (a,.inr (g,u))) =
      linearMaterialPotential (publicWeight w a g u) (fun j => raw (basicInput n I₀ U a j)) := by
  funext x
  fin_cases a <;> simp [characterPhysicalFields,numericalScalar,linearMaterialPotential,channel,
    publicWeight,basicInput,characterReadingMatrix,registerCoefficientMatrix,Fintype.sum_sum_type]

/-- Each true basic atom belongs to the complement of the genuinely
ordinary input list, independent of all old-line and bank patterns. -/
def basicOutside (pos : 0<n) (name : Fin (f+1) ≃ FullPositions n pos I₀) (a : Fin 2) (j : V) :
    {k : Original n I₀ V U ⊕ Supplies pos // k ∉ range (ordinaryPhysicalNames name Function.Embedding.inl)} :=
  ⟨.inl (basicInput n I₀ U a j),by
    intro h
    obtain ⟨s,hs⟩ := (ordinaryPhysicalNames_range name
      (Function.Embedding.inl : Original n I₀ V U ↪ _) (basicInput n I₀ U a j)).mp h
    fin_cases a <;> cases hs⟩

/-- The exact linear map on the complementary jet tuple for a public
first. It differentiates the original character with fixed numerical
coefficients and uses the same material basis as every held row. -/
def publicRead (pos : 0<n) (b : Module.Basis (Fin n) ℝ E) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (w : CharacterNumbers n U V (Bank n)) (a : Fin 2) (g : Fin (count n)) (h : Fin 2) (k : Fin n) :
    Companion (ordinaryPhysicalNames name (Function.Embedding.inl : Original n I₀ V U ↪ Original n I₀ V U ⊕ Supplies pos)) E →L[ℝ] ℝ :=
  ∑ j : V, publicWeight w a g h j • (ContinuousLinearMap.apply ℝ ℝ (b k)).comp
    ((ContinuousLinearMap.proj (basicOutside (U := U) pos name a j)).comp (ContinuousLinearMap.snd ℝ _ _))

theorem publicRead_companion (pos : 0<n) (b : Module.Basis (Fin n) ℝ E) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (w : CharacterNumbers n U V (Bank n)) (a : Fin 2) (g : Fin (count n)) (h : Fin 2) (k : Fin n)
    (jet : ScalarJets (Original n I₀ V U ⊕ Supplies pos) E) :
    publicRead pos b name w a g h k (companionRead (ordinaryPhysicalNames name Function.Embedding.inl) jet) =
      ∑ j : V, publicWeight w a g h j * (jet (.inl (basicInput n I₀ U a j))).2 (b k) := by
  simp only [publicRead,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rfl

theorem publicRead_chart (pos : 0<n) (b : Module.Basis (Fin n) ℝ E) (center : M)
    (w : CharacterNumbers n U V (Bank n)) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin p → ℝ) (x : M) (hx : x ∈ (extChartAt I center).source)
    (a : Fin 2) (g : Fin (count n)) (h : Fin 2) (k : Fin n) :
    let raw := affineGlobalField atlas f₀ (coords t)
    let G := characterPhysicalFields w (fun j => raw (.inl j))
    let jet := markedAffineAtlasJets atlas coords f₀ center id (t,extChartAt I center x)
    publicRead pos b name w a g h k (companionRead (ordinaryPhysicalNames name Function.Embedding.inl) jet) =
      intrinsicScalarFirst (I := I) (G (.inr (a,.inr (g,h)))) x (materialChartBasis b hx k) := by
  intro raw G jet
  let e := extChartAt I center
  let atoms := fun j => raw (.inl (basicInput n I₀ U a j))
  let coef := publicWeight w a g h
  have hs (i) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff atlas (coords t) i)
  have ident : G (.inr (a,.inr (g,h))) = linearMaterialPotential coef atoms := public_scalar w _ a g h
  rw [publicRead_companion,ident]
  change _ = (mvfderiv I (linearMaterialPotential coef atoms) x) (materialChartBasis b hx k)
  rw [materialChartBasis_first b hx _ (linearMaterialPotential_smooth coef atoms (fun j => hs _)) k]
  have he := DFunLike.congr_fun (chart_first_sum coef atoms (fun j => hs _) center (e.map_source hx)) (b k)
  have hjet (j : V) : (jet (.inl (basicInput n I₀ U a j))).2 (b k) =
      fderiv ℝ (atoms j ∘ (extChartAt I center).symm) (e x) (b k) := rfl
  calc
    _ = ∑ j : V, coef j * fderiv ℝ (atoms j ∘ (extChartAt I center).symm) (e x) (b k) := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun z : ℝ => coef j * z) (hjet j)
    _ = _ := by
      simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] using he.symm

/-- Four coefficients per group yield every public bilinear block, with
no relation assumed between masks, angles or the two true outputs. -/
def publicProducts {T : Type*} [AddCommMonoid T] [Module ℝ T]
    (α : Fin 2 → Fin (count n) → Fin 2 → T →ₗ[ℝ] ℝ) (v : Fin 2 → Fin (4*count n) → ℝ) :=
  ∑ a, ∑ j, v a j • (α a (publicEntries n j).1 (publicEntries n j).2.1).smulRight
    (α a (publicEntries n j).1 (publicEntries n j).2.2)

/-- Named material family for the strengthened long test. All baseline
slots and complementary firsts are those of the actual rewritten
family. The identity in the auxiliary code simply stores both complete
ordered lists of public coefficients. -/
def masterLongFamily (pos : 0<n) (b : Module.Basis (Fin n) ℝ E) (center : M)
    (num : CharacterNumbers n U V (Bank n)) (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (κ : Supplies pos → M → ℝ) (hk : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (κ i)) :
    NamedMaterialFamily n (f+1) (4*count n) (4*count n) E (Original n I₀ V U ⊕ Supplies pos) E :=
  let F := rewrittenFamily pos b center num layout c name κ hk
  {unrelated := F.unrelated
   names := F.names
   basis := b
   host := F.host
   hostOpen := F.hostOpen
   foot := id
   footSmooth := contDiff_id.contDiffOn
   D := fun _ _ => 1
   DSmooth := contDiff_const.contDiffOn
   C := 1
   other := F.other
   otherSmooth := F.otherSmooth
   H := fun z a j s t => publicRead pos b name num a (publicEntries n j).1 (publicEntries n j).2.1 s z.2 *
     publicRead pos b name num a (publicEntries n j).1 (publicEntries n j).2.2 t z.2
   HSmooth := by
     apply contDiffOn_pi.mpr; intro a
     apply contDiffOn_pi.mpr; intro j
     apply contDiffOn_pi.mpr; intro s
     apply contDiffOn_pi.mpr; intro t
     exact (((publicRead pos b name num a (publicEntries n j).1 (publicEntries n j).2.1 s).contDiff.comp contDiff_snd).mul
       ((publicRead pos b name num a (publicEntries n j).1 (publicEntries n j).2.2 t).contDiff.comp contDiff_snd)).contDiffOn}

/-- The additional absolute fee is eight times the number of public
groups. The sparse-register capacity already purchased in the main
election covers this number on the original absolute tail. -/
theorem masterLong_dimension (b : Module.Basis (Fin n) ℝ E) (pos : 0<n) (hq : f+1 = (n-1).choose 2)
    (hsize : 2*(4*(extendedDegree (oldDegree n)+1)) ≤ n) :
    Module.finrank ℝ E + f + 2*(4*count n) < (n+1).choose 2 := by
  have hd := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)
  have haux : 0+1+2*(4*count n) < n := by
    rw [extendedDegree_formula] at hsize
    simp only [count,groupCount,codeDimension,siteColorBound]
    omega
  have dim := physical_mark_dim_lt (p := 0) (m := 4*count n) pos hq haux
  rw [mark_finrank] at dim
  omega

/-- For one raw tuple no long relation can be cancelled by *any* ordered
public-block coefficients at any material point. The library of names
and the two rewrite cutoffs were frozen before taking this section. -/
theorem ae_long_public_products (pos : 0<n) (hq : f+1 = (n-1).choose 2)
    (hsize : 2*(4*(extendedDegree (oldDegree n)+1)) ≤ n)
    (b : Module.Basis (Fin n) ℝ E) (num : CharacterNumbers n U V (Bank n))
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (c : Edge (oldIncidence pos) → ℝ)
    (name : Fin (f+1) ≃ FullPositions n pos I₀) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
      let raw := affineGlobalField A f₀ (coords t)
      let G := characterPhysicalFields num (fun i => raw (.inl i))
      let F := scalar layout c G ρ (fun j => raw (.inr (.inl j))) θ (fun a j => raw (.inr (.inr (a,j))))
      ∀ x (w : Fin (f+1) → ℝ), 3*n < unrelatedCount (ordinarySlots name) w →
      ∀ v : Fin 2 → Fin (4*count n) → ℝ,
        (∑ i, w i • intrinsicScalarSquare (I := I) (F (name i)) x) +
          publicProducts (fun a g j => intrinsicScalarFirst (I := I) (G (.inr (a,.inr (g,j)))) x) v ≠ 0 := by
  let cut := slotCutoff (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) ρ θ
  have hcut (i : Supplies pos) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (cut i) := by cases i <;> first | exact hρ _ | exact hθ _
  let Fm (z : A.centers) := masterLongFamily pos b (z : M) num layout c name cut hcut
  have each (z : A.centers) := (Fm z).ae_no_large_material_null A coords f₀ hf (z : M) (fun _ h => h) pos
    (masterLong_dimension b pos hq hsize)
  filter_upwards [ae_all_iff.mpr each] with t ht
  intro raw G F x w hlong v hz
  obtain ⟨z,hx,_⟩ := A.covers x
  let β := materialChartBasis b hx
  let e := extChartAt I (z : M)
  let y := e x
  let jet := markedAffineAtlasJets A coords f₀ (z : M) id (t,y)
  have hraw i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff A (coords t) i)
  have hG i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) := linearMaterialPotential_smooth _ _ (fun _ => hraw _)
  have hF i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i) :=
    (rewrittenScalar_atlasFirstFamily A b layout (fun _ : ℝ => c) (fun _ => continuous_const)
      (fun i _ => G i) (fun i => AtlasFirstFamily.fixed A b _ (hG i)) ρ (fun j => raw (.inr (.inl j)))
      θ (fun a j => raw (.inr (.inr (a,j)))) hρ (fun _ => hraw _) hθ (fun _ _ => hraw _) i).1 0
  have first (i : Fin (f+1)) (j : Fin n) : (Fm z).firsts y jet i j =
      intrinsicScalarFirst (I := I) (F (name i)) x (β j) :=
    (rewrittenFamily_chart_first pos b (z : M) num layout c name ρ θ hρ hθ A coords f₀ hf t y
      (e.map_source hx) i j).trans (materialChartBasis_first b hx _ (hF _) j).symm
  have pub (a : Fin 2) (j : Fin (4*count n)) (s t' : Fin n) :
      (Fm z).H (y,companionRead (Fm z).names jet) a j s t' =
        intrinsicScalarFirst (I := I) (G (.inr (a,.inr ((publicEntries n j).1,(publicEntries n j).2.1)))) x (β s) *
        intrinsicScalarFirst (I := I) (G (.inr (a,.inr ((publicEntries n j).1,(publicEntries n j).2.2)))) x (β t') :=
    congrArg₂ (· * ·) (publicRead_chart pos b (z : M) num name A coords f₀ hf t x hx a _ _ s)
      (publicRead_chart pos b (z : M) num name A coords f₀ hf t x hx a _ _ t')
  apply ht z y (e.map_source hx) w (by simpa [Fm,masterLongFamily,rewrittenFamily,fundedBaselineFamily] using hlong) v
  change materialM1 ((Fm z).firsts y jet) ((Fm z).H (y,companionRead (Fm z).names jet))
    (1 : Matrix (Fin (4*count n)) (Fin (4*count n)) ℝ) (fun _ => 1) w v = 0
  ext s t'
  have hv := congrArg (fun Z : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ => Z (β s) (β t')) hz
  simp only [publicProducts,intrinsicScalarSquare,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply,smul_eq_mul,LinearMap.zero_apply,mul_assoc] at hv
  simp only [materialM1,combination,one_mul,Matrix.one_mulVec,Matrix.add_apply,Matrix.sum_apply,
    Matrix.smul_apply,Funded.covectorSquare,Matrix.of_apply,Matrix.zero_apply,Pi.smul_apply,
    smul_eq_mul,first,mul_assoc]
  refine Eq.trans ?_ hv
  apply congrArg₂ (fun x y : ℝ => x+y) rfl
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  change v a j * (Fm z).H (y,companionRead (Fm z).names jet) a j s t' = _
  exact congrArg (fun z : ℝ => v a j * z) (pub a j s t')

/-- Evaluate a masked physical group Hessian directly on the two true
public covectors of that group. Its coefficient may vary with every
earlier election and with the material point. -/
def groupTensor {T : Type*} [AddCommMonoid T] [Module ℝ T]
    (α : Fin 2 → T →ₗ[ℝ] ℝ) (θ φ : ℝ) : T →ₗ[ℝ] T →ₗ[ℝ] ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, primaryHessian θ φ i j • (α i).smulRight (α j)

/-- Pull the complete masked and coded Hessian family into the two
vectors of public products. No division by a mask or master amplitude
occurs. A disabled block is allowed to vanish. -/
theorem publicProducts_hessians {T : Type*} [AddCommMonoid T] [Module ℝ T]
    (α : Fin 2 → Fin (count n) → Fin 2 → T →ₗ[ℝ] ℝ)
    (coef mask θ φ : Fin 2 → Fin (count n) → ℝ) :
    publicProducts α (fun a j =>
      (coef a (publicEntries n j).1 * mask a (publicEntries n j).1) *
        primaryHessian (θ a (publicEntries n j).1) (φ a (publicEntries n j).1)
          (publicEntries n j).2.1 (publicEntries n j).2.2) =
      ∑ a, ∑ g, coef a g • (mask a g • groupTensor (α a g) (θ a g) (φ a g)) := by
  unfold publicProducts
  apply Finset.sum_congr rfl
  intro a _
  let term (z : Fin (count n) × Fin 2 × Fin 2) :=
    ((coef a z.1 * mask a z.1) * primaryHessian (θ a z.1) (φ a z.1) z.2.1 z.2.2) •
      (α a z.1 z.2.1).smulRight (α a z.1 z.2.2)
  calc
    _ = ∑ z, term z := (publicEntries n).sum_comp term
    _ = _ := by simp only [Fintype.sum_prod_type,term,groupTensor,Finset.smul_sum,smul_smul,mul_assoc]

/-- The original masked, pulse-weighted long-support M1 exclusion.
The vectors are truly arbitrary and the phase values can be chosen at
each point after the raw fields, the master code and the masks. -/
theorem ae_rewritten_master_M1 (pos : 0<n) (hq : f+1 = (n-1).choose 2)
    (hsize : 2*(4*(extendedDegree (oldDegree n)+1)) ≤ n)
    (b : Module.Basis (Fin n) ℝ E) (num : CharacterNumbers n U V (Bank n))
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (c : Edge (oldIncidence pos) → ℝ)
    (name : Fin (f+1) ≃ FullPositions n pos I₀) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
      let raw := affineGlobalField A f₀ (coords t)
      let G := characterPhysicalFields num (fun i => raw (.inl i))
      let F := scalar layout c G ρ (fun j => raw (.inr (.inl j))) θ (fun a j => raw (.inr (.inr (a,j))))
      ∀ x (D z : Fin (f+1) → ℝ), 3*n < unrelatedCount (ordinarySlots name) (fun i => D i*z i) →
      ∀ (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (v : Fin 2 → Fin (colors n) → ℝ)
        (mask u v' : Fin 2 → Fin (count n) → ℝ),
        (∑ i, (D i*z i) • intrinsicScalarSquare (I := I) (F (name i)) x) +
          (∑ a, ∑ g, C.mulVec (v a) g • (mask a g • groupTensor
            (fun j => intrinsicScalarFirst (I := I) (G (.inr (a,.inr (g,j)))) x) (u a g) (v' a g))) ≠ 0 := by
  filter_upwards [ae_long_public_products pos hq hsize b num layout c name ρ θ hρ hθ A coords f₀ hf] with t ht
  intro raw G F x D z hlong C v mask u v' hzero
  let α (a : Fin 2) (g : Fin (count n)) (j : Fin 2) := intrinsicScalarFirst (I := I) (G (.inr (a,.inr (g,j)))) x
  let coef (a : Fin 2) := C.mulVec (v a)
  let coeff (a : Fin 2) (j : Fin (4*count n)) :=
    coef a (publicEntries n j).1 * mask a (publicEntries n j).1 *
      primaryHessian (u a (publicEntries n j).1) (v' a (publicEntries n j).1)
        (publicEntries n j).2.1 (publicEntries n j).2.2
  apply ht x (fun i => D i*z i) hlong coeff
  change (∑ i, (D i*z i) • intrinsicScalarSquare (I := I) (F (name i)) x) + publicProducts α coeff = 0
  rw [show publicProducts α coeff = _ from publicProducts_hessians α coef mask u v']
  exact hzero

#print axioms publicRead_chart
#print axioms ae_rewritten_master_M1

end CriticalEmbedding.Coefficients.FlagStarRows
