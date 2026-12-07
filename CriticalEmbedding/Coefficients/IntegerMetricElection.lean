import CriticalEmbedding.Coefficients.IntegerRewrittenElection
import CriticalEmbedding.Coefficients.PrescribedMetricIntegerTransfer

/-! The very same integral scalar table, shifts and raw functions satisfy
the original positive metric separation, the rewritten corank and the
directional graph and prefix bounds. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Bundle Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Continuation
open DenseFundedCharacters DenseRewrittenFunding
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ V U M E H : Type*} [Fintype I₀] [Fintype V] [Fintype U] {n p q v h k f : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

variable {Mark : Type*} [Fintype Mark]

/-- The metric representative is the same list of restored scalar
potentials on which both compact row tests and all graph bills hold. -/
def IntegerMetricFiber (pos : 0 < n) (Cdrop : ℕ)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (orig : Fin v ≃ PhysicalVertices n I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (c : PhysicalShift n pos) (m₀ : MasterChoices n) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (old : Set (OldLine n → M → ℝ)) (lib : Set (Fin 2 → M → ℝ))
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (w : CharacterNumbers n U V (Bank n)) (t : Fin p → ℝ) : Prop :=
      let raw := affineGlobalField atlas f₀ (coords t)
      let atoms := fun i => raw (.inl i)
      let supply := fun j => raw (.inr (.inl j))
      let bank := fun a j => raw (.inr (.inr (a,j)))
      ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ lib, ∃ sw ∈ lib,
        MaterialFlagProgram (I := I) (pointShift c) (originalFields (characterPhysicalFields w atoms)) ρ sf ∧
        (∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a) ∧ range (θ a) ⊆ Icc 0 1) ∧
        (∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (sw a) ∧ range (sw a) ⊆ Icc 0 1) ∧
        NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw ∧
        (let F := scalar (layout m₀) c (characterPhysicalFields w atoms) ρ supply θ bank
         rewrittenRowsGood (I := I) (fun i => F (name i)) name (fun a => tsupport (sw a))) ∧
        ∀ J : Set (AllCoordinates n pos U V), IsOpen J → ((w,c),m₀) ∈ J →
        ∃ (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n),
          IsCandidatePair pos axis T Nmin z m ∧ ((z.normalized axis,z.normalizedShift),m) ∈ J ∧ DirectedMasterFunding.Good m ∧
          Pass Cdrop pos name orig (Function.Embedding.inl : Original n I₀ V U ↪ _) reserve atlas coords f₀ b t
            (layout m) z.actualShift (z.integerRead axis) ∧
          rewrittenRowsGood (I := I) (restoredScalarList pos axis z m name ρ θ raw) name (fun a => tsupport (sw a)) ∧
          (∀ x : M, intrinsicPrescribedSeparation g (restoredScalarList pos axis z m name ρ θ raw) x) ∧
          ∀ x : M, ∃ center : atlas.centers, x ∈ (extChartAt I (center : M)).source ∧
            let α := affineRestrictedElementaryReadings atlas f₀ b (Function.Embedding.inl : Original n I₀ V U ↪ _)
              (Equiv.refl (Fin n)).toEmbedding (center : M) (coords t,extChartAt I (center : M) x)
            ∀ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
              ∀ a ≥ n-2, ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a →
              sampledGraphNullity g.val (H₀ * actualSparseColumns (orig.trans channel) (z.integerRead axis) α) ≤
                16*(extendedDegree (oldDegree n)+1)

private theorem assemble_integer_metric (pos : 0 < n) (Cdrop : ℕ)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (orig : Fin v ≃ PhysicalVertices n I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (c : PhysicalShift n pos) (m₀ : MasterChoices n) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (old : Set (OldLine n → M → ℝ)) (lib : Set (Fin 2 → M → ℝ))
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (w : CharacterNumbers n U V (Bank n)) (t : Fin p → ℝ)
    (seed : IntegerRewriteFiber pos Cdrop axis T Nmin orig reserve atlas coords f₀ b c m₀ name old lib w t)
    (metric : ∀ i : RegionIndex n pos U V (Bank n), ∀ j : MasterIndex n,
      let raw := affineGlobalField atlas f₀ (coords t)
      ∀ ρ ∈ old, ∀ θ ∈ lib, ∀ sf,
        MaterialFlagProgram (I := I) (pointShift c) (originalFields (characterPhysicalFields w (fun k => raw (.inl k)))) ρ sf →
        (∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a) ∧ range (θ a) ⊆ Icc 0 1) →
        ∀ x, intrinsicPrescribedSeparation g (restoredScalarList pos axis (candidate pos axis T Nmin i) (masterCandidate j) name ρ θ raw) x) :
    IntegerMetricFiber pos Cdrop axis T Nmin orig reserve atlas coords f₀ b c m₀ name old lib g w t := by
  intro raw atoms supply bank
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,hreg,hreg',tubes,realSeed,chooseInt⟩ := seed
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,hreg,hreg',tubes,realSeed,?_⟩
  intro region hr hmem
  obtain ⟨z,m,hcand,hz,hm,hpass,hfull,hgraph⟩ := chooseInt region hr hmem
  obtain ⟨i,j,hzi,hmj⟩ := hcand
  refine ⟨z,m,⟨i,j,hzi,hmj⟩,hz,hm,hpass,hfull,?_,hgraph⟩
  rw [hzi,hmj]
  exact metric i j ρ hρ θ hθ sf prog hreg

/-- The scalar and metric elections share the numerical and affine
parameters, before the choice of either cutoff or an integral candidate. -/
theorem ae_integer_metric_geometry (pos : 0 < n) (hq : f+1 = (n-1).choose 2)
    (hg : max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n)
    (Cdrop : ℕ) (hpref : (absoluteComplexStallRealFee 0).choose ≤ n) (hreserve : max 36 (4*Cdrop+4) ≤ n)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (orig : Fin v ≃ PhysicalVertices n I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (c : PhysicalShift n pos) (hc : ∀ j, c j ≠ 0)
    (m₀ : MasterChoices n) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ lib : Set (Fin 2 → M → ℝ), lib.Countable ∧ BankCutoffLibrary (I := I) lib ∧
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n I₀) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), IntegerMetricFiber pos Cdrop axis T Nmin orig reserve atlas coords f₀ b c m₀ name old lib g (num u) t := by
  obtain ⟨old,hold,lib,hlib,hl,main⟩ := ae_integer_rewritten_geometry pos hq hg Cdrop hpref hreserve axis T Nmin u₀ v₀
    orig reserve atlas coords num f₀ hf b c hc m₀ name
  have metric := ae_restoredMetricFromSeedCutoffs pos (by omega) hq axis T Nmin name old hold lib hlib atlas coords f₀ hf b g
  refine ⟨old,hold,lib,hlib,hl,?_⟩
  filter_upwards [main] with u hu
  intro ho hp
  filter_upwards [hu ho hp,metric] with t seed hm
  exact assemble_integer_metric pos Cdrop axis T Nmin orig reserve atlas coords f₀ b c m₀ name old lib g _ t seed
    (fun i j ρ hρ θ hθ sf => hm i j ρ hρ θ hθ c _ sf)

/-- Every prescribed nonempty open numerical region contains such a joint section. -/
theorem elect_integer_metric_geometry (pos : 0 < n) (hq : f+1 = (n-1).choose 2)
    (hg : max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n)
    (Cdrop : ℕ) (hpref : (absoluteComplexStallRealFee 0).choose ≤ n) (hreserve : max 36 (4*Cdrop+4) ≤ n)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (orig : Fin v ≃ PhysicalVertices n I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (c : PhysicalShift n pos) (hc : ∀ j, c j ≠ 0)
    (m₀ : MasterChoices n) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (W : Set (CharacterNumbers n U V (Bank n))) (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ lib : Set (Fin 2 → M → ℝ), lib.Countable ∧ BankCutoffLibrary (I := I) lib ∧
    ∃ w ∈ W, ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), IntegerMetricFiber pos Cdrop axis T Nmin orig reserve atlas coords f₀ b c m₀ name old lib g w t := by
  obtain ⟨old,hold,lib,hlib,hl,w,hw,main⟩ := elect_integer_rewritten_geometry pos hq hg Cdrop hpref hreserve axis T Nmin
    u₀ v₀ orig reserve atlas coords num f₀ hf b c hc m₀ name W hW hne
  have metric := ae_restoredMetricFromSeedCutoffs pos (by omega) hq axis T Nmin name old hold lib hlib atlas coords f₀ hf b g
  refine ⟨old,hold,lib,hlib,hl,w,hw,?_⟩
  filter_upwards [main,metric] with t seed hm
  exact assemble_integer_metric pos Cdrop axis T Nmin orig reserve atlas coords f₀ b c m₀ name old lib g _ t seed
    (fun i j ρ hρ θ hθ sf => hm i j ρ hρ θ hθ c _ sf)

#print axioms elect_integer_metric_geometry

end CriticalEmbedding.Coefficients.FlagStarRows
