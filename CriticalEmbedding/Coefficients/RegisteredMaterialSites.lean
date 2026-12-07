import CriticalEmbedding.Coefficients.FundedMaterialSites

/-! The concrete scalar potentials belonging to the jointly elected
registers. Their chart first table is the one already used by the
parameter and offset election, in the same numeric order. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Function Matrix Bundle Manifold Filter Incidence Incidence.JointDetector Incidence.OldClassification
  Incidence.OldRows Incidence.BaselineBlocks Incidence.MasterGroup Incidence.FundedBaseline Continuation
open scoped Classical BigOperators Topology ContDiff AtlasParameterInstances

section Register

variable {O A B L R U J : Type*} [Fintype O] [Fintype A] [Fintype B] [Fintype L] [Fintype R] [Fintype U] [Fintype J]

private def repeatOne (S : Type*) [Fintype S] : (S → ℝ) →L[ℝ] (S → Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj i

def registeredScalarRead
    (oL : Matrix O L ℝ) (oR : Matrix O R ℝ) (w : RegisterCells O U A L B R → ℝ) (j : RegisteredNames O A B J) :
    (RegisteredInputs L R U J → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).comp ((ContinuousLinearMap.proj j).comp
    ((registeredSampleMap 1 oL oR (fun i u => w (.inl (i,u))) (fun i l => w (.inr (.inl (i,l))))
      (fun i r => w (.inr (.inr (i,r))))).comp (repeatOne _)))

theorem registeredScalarRead_column {n : ℕ} (oL : Matrix O L ℝ) (oR : Matrix O R ℝ)
    (w : RegisterCells O U A L B R → ℝ) (j : RegisteredNames O A B J)
    (raw : RegisteredInputs L R U J → Fin n → ℝ) (a : Fin n) :
    registeredScalarRead oL oR w j (fun u => raw u a) =
      registeredSampleMap n oL oR (fun i u => w (.inl (i,u))) (fun i l => w (.inr (.inl (i,l))))
        (fun i r => w (.inr (.inr (i,r)))) raw j a := by
  let oldFree : Matrix O U ℝ := Matrix.of (fun i u => w (.inl (i,u)))
  let left : Matrix A L ℝ := Matrix.of (fun i l => w (.inr (.inl (i,l))))
  let right : Matrix B R ℝ := Matrix.of (fun i r => w (.inr (.inr (i,r))))
  let one : RegisteredInputs L R U J → Fin 1 → ℝ := fun u _ => raw u a
  change registeredSampleMap 1 oL oR oldFree left right one j 0 =
    registeredSampleMap n oL oR oldFree left right raw j a
  have lhs := congrFun (congrFun (registeredSampleMap_apply oL oR oldFree left right one) j) 0
  have rhs := congrFun (congrFun (registeredSampleMap_apply oL oR oldFree left right raw) j) a
  refine lhs.trans (Eq.trans ?_ rhs.symm)
  rcases j with o | (l | (r | h)) <;> simp [registerSynthesis,Matrix.mul_apply,Matrix.add_apply,one] <;> rfl

end Register

section Chart

variable {O A B L R U J E H M N : Type*} [Fintype O] [Fintype A] [Fintype B] [Fintype L] [Fintype R] [Fintype U]
  [Fintype J] [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {p n v : ℕ}

def registeredScalarFields (oL : Matrix O L ℝ) (oR : Matrix O R ℝ)
    (w : RegisterCells O U A L B R → ℝ) (inputs : RegisteredInputs L R U J ↪ N)
    (G : N → M → ℝ) (j : RegisteredNames O A B J) (x : M) : ℝ :=
  registeredScalarRead oL oR w j (fun i => G (inputs i) x)

theorem registeredScalarFields_smooth (oL : Matrix O L ℝ) (oR : Matrix O R ℝ)
    (w : RegisterCells O U A L B R → ℝ) (inputs : RegisteredInputs L R U J ↪ N)
    (G : N → M → ℝ) (hg : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i)) (j : RegisteredNames O A B J) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (registeredScalarFields oL oR w inputs G j) :=
  (registeredScalarRead oL oR w j).contDiff.contMDiff.comp (contMDiff_pi_module_iff.mpr (fun i => hg (inputs i)))

/-- With the material basis carried to the physical tangent fiber, each
column of the raw-election matrix is the derivative of its own global
registered scalar. This equality is proved through the chart, with both
numeric matrices and all free input names held fixed. -/
theorem affineRegisteredPlaneTable_intrinsic (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (oL : Matrix O L ℝ) (oR : Matrix O R ℝ) (w : RegisterCells O U A L B R → ℝ)
    (inputs : RegisteredInputs L R U J ↪ N) (e : Fin v ≃ RegisteredNames O A B J)
    (t : Fin p → ℝ) (c x : M) (hx : x ∈ (extChartAt I c).source) (a : Fin n) (j : Fin v) :
    let G := affineGlobalField atlas f₀ (coords t)
    let F := registeredScalarFields oL oR w inputs G
    affineRegisteredPlaneTable atlas coords f₀ b inputs (Equiv.refl (Fin n)).toEmbedding c e oL oR w
      (t,extChartAt I c x) a j = mvfderiv I (F (e j)) x (materialChartBasis b hx a) := by
  intro G F
  let C := extChartAt I c
  let y := C x
  let g (u : RegisteredInputs L R U J) := G (inputs u) ∘ C.symm
  let D := ContinuousLinearMap.pi fun u => fderiv ℝ (g u) y
  let S := registeredScalarRead oL oR w (e j)
  have hy : y ∈ C.target := C.map_source hx
  have hG (i : N) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) := (hf i).add (finiteJetField_contMDiff atlas (coords t) i)
  have hF := registeredScalarFields_smooth oL oR w inputs G hG (e j)
  have hd (u) : DifferentiableAt ℝ (g u) y := ((((hG (inputs u)).comp_contMDiffOn
    (contMDiffOn_extChartAt_symm c)).contDiffOn).contDiffAt ((isOpen_extChartAt_target (I := I) c).mem_nhds hy)).differentiableAt (by simp)
  have hD : HasFDerivAt (fun z u => g u z) D y := hasFDerivAt_pi.mpr fun u => (hd u).hasFDerivAt
  rw [materialChartBasis_first b hx _ hF]
  change registeredSampleMap n oL oR _ _ _
    (affineRestrictedElementaryReadings atlas f₀ b inputs (Equiv.refl (Fin n)).toEmbedding c (coords t,y)) (e j) a =
      fderiv ℝ (fun z => S (fun u => g u z)) y (b a)
  rw [← registeredScalarRead_column oL oR w]
  exact (DFunLike.congr_fun ((S.hasFDerivAt.comp y hD).fderiv) (b a)).symm

end Chart

section FullElection

variable {O A B L R U J E H M N I₀ Q T : Type*} [Fintype O] [Fintype A] [Fintype B]
  [Fintype L] [Fintype R] [Fintype U] [Fintype J] [Fintype N] [Fintype I₀] [Fintype Q] [Fintype T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {p n q v m : ℕ}

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) := Fintype.ofFinite _

/-- On the actual registered scalar family the funded formal tests imply
both intrinsic corank at most one and every colored-site property on the
intrinsic loss. The exact short witness is constructed from those tests;
the theorem has no material dimension-of-loss premise. -/
theorem ae_funded_registered_material_sites (hn : 0 < n)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (oL : Matrix O L ℝ) (oR : Matrix O R ℝ) (w : RegisterCells O U A L B R → ℝ)
    (hw : RegisteredShort.SmallRegisterRanks (J := J) (siteColorBound (2^retainedPlaneExponent n+1)) w)
    (inputs : RegisteredInputs L R U J ↪ N) (e₀ : Fin v ≃ RegisteredNames O A B J)
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullName (Name (fun i a => a ∈ oldRetainedLines n hn i) I₀) Q T)
    (e : Fin v ≃ FullVertex (OldVertices (Fin (2*n) ⊕ Fin (2*n)) (RetainedPlanePoint n) I₀ Q T) (Fin (m+12)) Q T) :
    let d := siteColorBound (2^retainedPlaneExponent n+1)
    let r := inverseShifts (O := OldIsolates I₀ Q T) c
    let bank := SharpBaseline.fundedSquares layout enabled c name
    let support := fun u => columnSet (combination bank u)
    let P (k : atlas.centers) (t : Fin p → ℝ) (x : M) (a : Fin n) (j) :=
      affineRegisteredPlaneTable atlas coords f₀ b inputs (Equiv.refl (Fin n)).toEmbedding k.val e₀ oL oR w
        (t,extChartAt I k.val x) a (e.symm j)
    ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin p → ℝ)),
      let G j := registeredScalarFields oL oR w inputs (affineGlobalField atlas f₀ (coords t)) (e₀ (e.symm j))
      let F i := linearMaterialPotential (tableFirst layout enabled (old c) (fallback c) (name i)) G
      (∀ x : M, ∃ k : atlas.centers, x ∈ (extChartAt I k.val).source ∧
        let Pₓ := Matrix.of (P k t x)
        let actual := actualRows Pₓ bank
        (∀ u, combination actual u = 0 → (combination bank u).rank ≤ 2) ∧
        (∀ u z, combination actual u = 0 → combination actual z = 0 → u ≠ 0 → z ≠ 0 →
          Module.finrank ℝ (Funded.supportedFirstKernel Pₓ (support u ∪ support z)) ≤ 1) ∧
        (∀ j, Issued r j → flagReading r j (Pₓ.submatrix id Sum.inl) ≠ 0) ∧
        (∀ u, combination actual u = 0 → u ≠ 0 → ∀ a, enabled a →
          LinearIndependent ℝ (fun j : {i // i ∈ support u ∧ tag i = some a} => Pₓ.col j.val))) →
      (∀ x, Module.finrank ℝ (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x)).ker ≤ 1) ∧
      HasColoredMaterialSites q d (intrinsicSquareLoss (I := I) F) := by
  intro d r bank support P
  have hz := ae_affine_registered_colored_sites w hw oL oR e₀ atlas coords f₀ hf b inputs q d
    (by dsimp [d,siteColorBound]; omega)
  filter_upwards [hz] with t hsites
  intro G F tests
  have hsG (j) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G j) := registeredScalarFields_smooth oL oR w inputs _
    (fun i => (hf i).add (finiteJetField_contMDiff atlas (coords t) i)) _
  have hsF (i : Fin q) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i) := linearMaterialPotential_smooth _ G hsG
  have both (x : M) : Module.finrank ℝ
      (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x)).ker ≤ 1 ∧
      (x ∈ intrinsicSquareLoss (I := I) F → ∃ k : atlas.centers, x ∈ (extChartAt I k.val).source ∧
        ShortWitness d (affineRegisteredPlaneTable atlas coords f₀ b inputs (Equiv.refl (Fin n)).toEmbedding k.val e₀ oL oR w
          (t,extChartAt I k.val x))) := by
    obtain ⟨k,hx,hr,hu,hflag,hbank⟩ := tests x
    let β := materialChartBasis b hx
    have heq : basisFirstMatrix β (fun j => intrinsicScalarFirst (I := I) (G j) x) = Matrix.of (P k t x) := by
      ext a j
      exact (affineRegisteredPlaneTable_intrinsic atlas coords f₀ hf b oL oR w inputs e₀ t k.val x hx a (e.symm j)).symm
    have h := intrinsic_funded_short_witness hn x β layout enabled c hc name e G hsG
    dsimp only at h
    rw [heq] at h
    obtain ⟨hcor,hshort⟩ := h hr hu hflag hbank
    refine ⟨hcor,?_⟩
    rintro ⟨u,hne,hnull⟩
    refine ⟨k,hx,?_⟩
    have out := hshort u hne hnull
    simpa only [P,Matrix.of_apply,Equiv.symm_apply_apply] using out
  exact ⟨fun x => (both x).1,hsites _ (intrinsicSquareLoss_compact atlas b F hsF) (fun x => (both x).2)⟩

end FullElection

#print axioms affineRegisteredPlaneTable_intrinsic
#print axioms ae_funded_registered_material_sites

end CriticalEmbedding.Coefficients
