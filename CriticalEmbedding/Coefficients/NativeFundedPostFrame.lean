import CriticalEmbedding.Coefficients.NativeFundedSeedStarts
import CriticalEmbedding.Coefficients.NativePreterminalGramElection

import CriticalEmbedding.Coefficients.OriginalCompleteNormalPacket
import CriticalEmbedding.Coefficients.NativePrefixChartReadings

/-! # Full registered graph frames on the actual polar patches

The horizontal axes of the ordinary seed are smooth on the reference
normal chart. The named and pulse entries agree with the actual graph
columns, so the paid ordinary start already controls their regularity.
A late absolute width then bounds the entire seed on each compact buffer.
-/


noncomputable section

namespace CriticalEmbedding.Coefficients.NativeStress

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable («D» : NativeInventory IM M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := Model) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)


open GlobalEmbedding.NormalPolar Reference SignedPencils.P04 Endpoint
open Installation.PolarGap Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.FirstJetClass Installation.FiniteStageMetricBudget
open Convergence Convergence.Smoothing
attribute [local instance] FlagStarRows.rewrittenPlaneFintype FlagStarRows.rewrittenFlagFintype
section Complete

local notation "Rows" => Fin («D».beforePulse+1)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "Target" => CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (hw : ∀ i x, weight i x ≠ 0 → weak i x ∈ Nrm x) (hw₁ : ∀ i x, |weight i x| ≤ 1)
  (hunit : ∀ i x, weight i x ≠ 0 → inner ℝ (weak i x) (weak i x) = 1)

local notation "data₁" => innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak hw
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak hw hw₁ hunit
local notation "refMap" => graphRegisteredResidual data₁ f u height h₀ hu hh hi door weak hw

variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Rest))

include hw₁ hunit in
/-- The complete seed and the original horizontal basis can be retained
together with smooth ambient readings of every complementary column. -/
theorem elected_smooth_graph_seed (hf : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) (x₀ : M) :
    let U := {x : M | ‖(Nrm x).starProjection-(Nrm x₀).starProjection‖<1}
    IsOpen U ∧ x₀∈U ∧ ∃ B : ∀ x,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∃ S : ∀ x,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) graph₀ x,
        recipeInitialColumns names graph₀ S (graphCols).weak=graphCols ∧
        (∀ x (j : Rest),(S x (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr j))))).val=
          (refMap x (B x (EuclideanSpace.basisFun Rest ℝ j))).val) ∧
        ∀ i : Fin q,ContMDiffOn IM 𝓘(ℝ,Target) ∞
          (fun x => (S x (EuclideanSpace.basisFun (Fin q) ℝ i)).val) U := by
  intro U
  obtain ⟨op,hx,B,basis,bsm,beq,S,first,last⟩ := exists_inner_complete_frame
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (σ:=σ) (ε:=ε)
    (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
    (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (hw:=hw) (hw₁:=hw₁) (hunit:=hunit)
    names hf hiRef x₀
  refine ⟨op,hx,B,S,first,last,?_⟩
  let old := fun x => normalSpace (I:=IM) f x
  let newN := fun x => normalSpace (I:=IM) u x
  have pol : ContMDiffOn IM 𝓘(ℝ,ReferenceAmbient n →L[ℝ] ReferenceAmbient n) ∞
      (fun x => actualPolarOperator (newN x).starProjection (old x).starProjection) U :=
    contMDiffOn_actualPolarOperator IM _ _ U
      (smooth_immersion_normal_projection (I:=IM) u hu hi).contMDiffOn
      (smooth_immersion_normal_projection (I:=IM) f hf hiRef).contMDiffOn (fun x _ => door x)
  have weakSmooth (j : Rest) : ContMDiffOn IM 𝓘(ℝ,Target) ∞
      (fun x => (S x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j))))).val) U := by
    let ej := EuclideanSpace.basisFun Rest ℝ j
    let left := (graphLeft (2*n-1) («D».beforePulse+1)).toContinuousLinearMap
    have smooth : ContMDiffOn IM 𝓘(ℝ,Target) ∞
        (fun x => left (actualPolarOperator (newN x).starProjection (old x).starProjection (basis x ej))) U :=
      left.contMDiff.comp_contMDiffOn (pol.clm_apply (bsm.clm_apply contMDiffOn_const))
    apply smooth.congr
    intro x hx
    rw [last,graphRegisteredResidual_apply,beq x hx]
    change left ((actualNormalPolarEquiv (newN x) (old x) (door x) (B x ej)).val) =
      left (actualPolarOperator (newN x).starProjection (old x).starProjection (B x ej).val)
    rw [← actualNormalPolarEquiv_operator (newN x) (old x) (door x)] <;>
      simp only [ContinuousLinearMap.comp_apply,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have vert := actualHeightColumns_vertical_contMDiff (N:=(2*n-1)+(«D».beforePulse+1)) rfl
    data₁ f u height h₀ hu hh hi door weak hw
  intro i
  obtain ⟨k,rfl⟩ := names.symm.surjective i
  rcases k with a | (a | a)
  · change ContMDiffOn IM 𝓘(ℝ,Target) ∞ ((recipeInitialColumns names graph₀ S (graphCols).weak).measured a) U
    rw [first]
    exact (vert.1 a).contMDiffOn
  · cases a
    change ContMDiffOn IM 𝓘(ℝ,Target) ∞ (recipeInitialColumns names graph₀ S (graphCols).weak).spare U
    rw [first]
    exact vert.2.contMDiffOn
  · exact weakSmooth a

include hw₁ hunit in
/-- The same graph has a finite family of complete frames on buffered
reference-normal patches. The covering sets have half the polar gap of
the domains on which every axis is smooth. -/
theorem finite_elected_graph_seed_cover (hf : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) :
    let gap := fun a x : M => ‖(Nrm x).starProjection-(Nrm a).starProjection‖
    ∃ J : Finset M, (∀ x,∃ a∈J,gap a x < (1/2:ℝ)) ∧
      ∀ a∈J, IsCompact {x : M | gap a x≤1/2} ∧
        {x : M | gap a x≤1/2}⊆{x | gap a x<1} ∧
        ∃ B : ∀ x,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
          ∃ S : ∀ x,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) graph₀ x,
            recipeInitialColumns names graph₀ S (graphCols).weak=graphCols ∧
            (∀ x (h : Rest),(S x (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr h))))).val=
              (refMap x (B x (EuclideanSpace.basisFun Rest ℝ h))).val) ∧
            ∀ i : Fin q,ContMDiffOn IM 𝓘(ℝ,Target) ∞
              (fun x => (S x (EuclideanSpace.basisFun (Fin q) ℝ i)).val) {x | gap a x<1} := by
  classical
  intro gap
  have cont (a : M) : Continuous (gap a) :=
    ((smooth_immersion_normal_projection (I:=IM) f hf hiRef).continuous.sub continuous_const).norm
  let U := fun a : M => {x : M | gap a x<(1/2:ℝ)}
  have cover : (univ : Set M)⊆⋃ a,U a := by
    intro x _
    apply mem_iUnion.mpr
    refine ⟨x,?_⟩
    simp [U,gap]
  obtain ⟨J,all⟩ := isCompact_univ.elim_finite_subcover U (fun a => isOpen_lt (cont a) continuous_const) cover
  refine ⟨J,?_,?_⟩
  · intro x
    obtain ⟨a,ha⟩ := mem_iUnion.mp (all (mem_univ x))
    obtain ⟨mem,hit⟩ := mem_iUnion.mp ha
    exact ⟨a,mem,hit⟩
  · intro a _
    exact ⟨(isClosed_le (cont a) continuous_const).isCompact,fun _ h => lt_of_le_of_lt h (by norm_num : (1/2:ℝ)<1),
      (elected_smooth_graph_seed («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ)
        (ds:=ds) (σ:=σ) (ε:=ε) (strength:=strength) (weight:=weight) (u:=u) (height:=height)
        (h₀:=h₀) (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (hw:=hw) (hw₁:=hw₁)
        (hunit:=hunit) names hf hiRef a).2.2⟩

end Complete

#print axioms finite_elected_graph_seed_cover
end CriticalEmbedding.Coefficients.NativeStress
end

/-! # The complete reader after the paid ordinary and pulse history

The weighted weak entries in the ordinary inventory suffice even when
their material weights vanish. They give the geometry used by the pulse
estimate, with the same post-state that supplies its fitted shape error.
-/

noncomputable section
open Set Filter Function Manifold Bundle GlobalEmbedding.Paper
open scoped Topology ContDiff BigOperators Classical InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.PolarGap Installation.FiniteInstallationFamily
  Installation.DonorGramJets Installation.NativeAccelerationJets Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Endpoint Convergence Convergence.Smoothing

variable {n p m k q J : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E p
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

variable (data : Recipe M m k) (bank : InitialColumns M p m k) (F : M→Y)
  (e : OpenPartialHomeomorph M X)
local notation "inv" => (e.symm : X→M)
local notation "dᵉ" => data.inChart e
local notation "bᵉ" => bank.inChart e
local notation "Fᵉ" => F ∘ inv

/-- Cancel a nonzero weight only in the active summand. The ordinary
inner products and the true original unit conditions then give exactly
the bounds and the full normality of the current pulse acceleration. -/
theorem paid_pulse_seed_geometry (valid : bank.Valid (n:=n) data F)
    {Ω : ℕ → Set X} {base : FiniteInstallationFamily.Scale} {width : Fin m→FiniteInstallationFamily.Scale} {slope B a err C : ℝ}
    (old : OrdinaryPrefixBound J m dᵉ bᵉ (fun (i : Fin k) x => (data.inChart e).weight i x • (bank.inChart e).weak i x) Fᵉ Ω base width slope B a err C) :
    let st := ordinaryPrefix (n:=n) dᵉ bᵉ Fᵉ width (fun i => slope*(width i:ℝ)) m
    let spare := st.read (bᵉ).spare
    let weak := fun j => st.read ((bᵉ).weak j)
    ∀ x∈Ω m, (inner ℝ (spare x) (spare x)=1 ∧ (∀ i,|(dᵉ).weight i x|≤1) ∧
      ∀ i,(dᵉ).weight i x≠0 → inner ℝ (spare x) (weak i x)=0 ∧ inner ℝ (weak i x) (weak i x)=1) ∧
      ∀ θ,pulseK dᵉ bᵉ st (x,θ)∈firstJetNormal (fderiv ℝ st.F x) := by
  intro st spare weak x hx
  let I := ordinaryInventory bᵉ (fun (i : Fin k) x => (data.inChart e).weight i x • (bank.inChart e).weak i x)
  let s₀ : Fin m ⊕ (Unit ⊕ Fin k) := .inr (.inl ())
  let z₀ := fun i : Fin k => (.inr (.inr i) : Fin m ⊕ (Unit ⊕ Fin k))
  let H := firstJetNormal (fderiv ℝ st.F x)
  have pair (j) (i : Fin k) (nz : (dᵉ).weight i x≠0) :
      inner ℝ (st.read (I j) x) (weak i x)=inner ℝ (I j x) ((bᵉ).weak i x) := by
    have h := old.inner j (z₀ i) x hx
    have paid : st.read (I (z₀ i)) x = (dᵉ).weight i x • weak i x := map_smul (st.G x) _ _
    rw [paid] at h
    change inner ℝ (st.read (I j) x) ((dᵉ).weight i x • weak i x)=
      inner ℝ (I j x) ((dᵉ).weight i x • (bᵉ).weak i x) at h
    simp only [real_inner_smul_right] at h
    exact mul_left_cancel₀ nz h
  have readWeak (i : Fin k) : st.read (I (z₀ i)) x=(dᵉ).weight i x • weak i x := map_smul (st.G x) _ _
  have sp : spare x∈H := (old.materials s₀).2.2 x hx
  have wk (i : Fin k) (h : (dᵉ).weight i x≠0) : weak i x∈H := by
    have mem := (old.materials (z₀ i)).2.2 x hx
    rw [readWeak] at mem
    simpa only [smul_smul,inv_mul_cancel₀ h,one_smul] using H.smul_mem ((dᵉ).weight i x)⁻¹ mem
  constructor
  · refine ⟨(old.inner s₀ s₀ x hx).trans (valid.spare_inner (inv x)),fun i => valid.weight_abs i (inv x),?_⟩
    intro i nz
    have h := pair (z₀ i) i nz
    rw [readWeak] at h
    change inner ℝ ((dᵉ).weight i x • weak i x) (weak i x)=
      inner ℝ ((dᵉ).weight i x • (bᵉ).weak i x) ((bᵉ).weak i x) at h
    simp only [real_inner_smul_left] at h
    exact ⟨(pair s₀ i nz).trans (valid.spare_weak i (inv x) nz),
      (mul_left_cancel₀ nz h).trans (valid.weak_inner i (inv x) nz)⟩
  · intro θ
    change PulseWindowAcceleration.acceleration (spare x) (fun i => (dᵉ).weight i x) (fun i => weak i x) θ∈H
    rw [← PulseRotationBudget.modelAcceleration_actual]
    apply H.add_mem sp
    apply Submodule.sum_mem
    intro i _
    apply H.add_mem (H.smul_mem _ sp)
    apply H.smul_mem
    by_cases h : (dᵉ).weight i x=0
    · simp [h]
    · exact H.smul_mem _ (wk i h)

private theorem clip_weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j l : ℕ} {s : FiniteInstallationFamily.Scale} {U : Set X} {f : X→E} {v : ℝ} (le : j≤l) (h : WeightedJetBound l s U f v) :
    WeightedJetBound j s U f v := ⟨h.1,fun k hk y hy => h.2 k (hk.trans le) y hy⟩

/-- The early cap bounds every axis of the original post-pulse state.
The current first derivative and its gap come directly from the same
paid PrefixChartReadings. -/
theorem paid_complete_frame_readings (J : ℕ) (φ : Fin m→X→ℝ) (ψ : X→ℝ) (Ω : ℕ→Set X)
    (K : Fin m→Set X) (oΩ : ∀ i,IsOpen (Ω i)) (hK : ∀ i,IsCompact (K i))
    (inside : ∀ i,K i⊆Ω i.val) (nest : ∀ i,Ω (i.val+1)⊆K i)
    (ph : ∀ i,ContDiffOn ℝ ∞ (φ i) (Ω 0)) (Kp : Set X) (compact : IsCompact Kp)
    (ends : Kp⊆Ω m) (ps : ContDiffOn ℝ ∞ ψ (Ω m)) (B a R col : ℝ)
    (ha : 0<a) (hR : 0≤R) (hcol : 0≤col) :
    ∃ fee>0,∃ maxA>0,∀ (data : Recipe M m k) (bank : InitialColumns M p m k) (F : M→Y)
      (e : OpenPartialHomeomorph M X),
      let d := data.inChart e
      let b := bank.inChart e
      let init := F ∘ (e.symm : X→M)
      let weak := fun j x => d.weight j x • b.weak j x
      d.phase=φ → d.pulsePhase=ψ → bank.Valid (n:=n) data F →
      ∀ (S : ∀ x,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) F x)
        (base : FiniteInstallationFamily.Scale) (width : Fin m→FiniteInstallationFamily.Scale) (pulse : FiniteInstallationFamily.Scale) (A err stage cap : ℝ) (O : Set X),
      let L := A/(base:ℝ)
      let slope := fun i => L*(width i:ℝ)
      let pr := previousWidth base width m
      let axes := fun (i : Fin q) x => (S (e.symm x) ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val
      let post := pulseStep (n:=n) d b (ordinaryPrefix (n:=n) d b init width slope m) pulse (L*(pulse:ℝ))
      (base:ℝ)≤1 → 0<A → A≤maxA → (∀ i,(width i:ℝ)≤previousWidth base width i.val) → (pulse:ℝ)≤pr →
      IsOpen O → O⊆Kp → OrdinaryStart J d b weak init (Ω 0) base L B a R err →
      (∀ i,ContDiffOn ℝ ∞ (axes i) (Ω 0) ∧ WeightedJetBound (ordinaryGrade J m 0) base (Ω 0) (axes i) (max R 2) ∧
        ∀ x∈Ω 0,axes i x∈firstJetNormal (fderiv ℝ init x)) →
      (∀ i,ContDiffOn ℝ ∞ (d.weight i) (Ω m) ∧ WeightedJetBound J pr O (d.weight i) R) →
      ContDiffOn ℝ ∞ d.pulseAmplitude (Ω m) → WeightedJetBound J pr O d.pulseAmplitude R →
      OrdinaryPrefixBound J m d b weak init Ω base width L B a err stage →
      PrefixChartReadings data bank F e O J width pulse slope (L*(pulse:ℝ)) L B a col cap →
      ∀ i,ContDiffOn ℝ ∞ (post.read (axes i)) O ∧ WeightedJetBound J pulse O (post.read (axes i)) fee := by
  obtain ⟨fee,pos,maxA,apos,buy⟩ := exists_completePreterminalFrame_prices (p:=p) (q:=q) (k:=k)
    J φ ψ Ω K oΩ hK inside nest ph Kp compact ends ps B a R col ha hR hcol
  refine ⟨fee,pos,maxA,apos,?_⟩
  intro data bank F e d b init weak hφ hψ valid S base width pulse A err stage cap O L slope pr axes post
    unit positive small down pd openO sub start readAxes weights amp ampBudget prefix paid
  have geom := paid_pulse_seed_geometry data bank F e valid prefix
  have eq : realize (n:=n) d b init width slope pulse (L*(pulse:ℝ)) (m+1)=post := by
    simp only [post,realize,if_neg (Nat.not_succ_le_self m)]
  have value := buy d hφ hψ base width pulse A err unit positive small down pd b init axes O openO sub
    start readAxes weights amp ampBudget (fun x hx => (geom x hx).1) (fun x hx => (geom x (ends (sub hx))).2)
    (by simpa only [eq] using paid.post_smooth)
    (by simpa only [eq] using clip_weighted (show J≤J+2 by omega) paid.first_bound)
    (fun x hx => by simpa only [eq] using (paid.derivative_gap x hx).le)
  simpa only [eq] using value

section CompleteWindow

variable {Reg Lab Donor Copy Rest : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy] [Fintype Rest]
variable {d : ℕ}

/-- The current full reader and the raw held-tensor error are priced on
one actual post-pulse history. The error is the fitted second fundamental
tensor from the prefix reading, with the two frame arguments quantified
before its derivative is taken. -/
theorem paid_complete_held_history (w : Window Reg Lab Donor Copy n d p)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (baseData : Recipe M m k) (χ : Fin m→M→ℝ)
    (F : M→Y) (S : ∀ x,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) F x)
    (weak : Fin k→M→Y) (width : Fin m→FiniteInstallationFamily.Scale) (pulse : FiniteInstallationFamily.Scale) (slope : ℝ)
    (e : OpenPartialHomeomorph M X) (he : e∈IsManifold.maximalAtlas IM ∞ M)
    (O : Set X) (opened : IsOpen O) (inside : O⊆e.target) (maps : MapsTo w.point w.domain O)
    (wd : IsOpen w.domain) (obs : w.observations⊆w.domain) (small : (w.scale:ℝ)≤pulse)
    (strong : 1≤w.C) (axisBill cutBill B a col cap : ℝ) (hcut : 0≤cutBill) :
    let data := strengthRecipe baseData χ w.C
    let cols := recipeInitialColumns names F S weak
    let height := fun i => slope*(width i:ℝ)
    let u := slope*(pulse:ℝ)
    let st := realize (n:=n) data cols F width height pulse u
    let bank := cols.inChart e
    let cd := data.inChart e
    let prior := ordinaryPrefix (n:=n) cd bank (F ∘ (e.symm : X→M)) width height m
    let post := pulseStep (n:=n) cd bank prior pulse u
    let axes := fun (i : Fin q) x => (S (e.symm x) ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val
    ∀ (valid : cols.Valid (n:=n) data F) (doors : ∀ j≤m,ProjectionDoor (n:=n) (st j).F (st (j+1)).F),
      PrefixChartReadings data cols F e O J width pulse height u slope B a col cap →
      (∀ i, ContDiffOn ℝ ∞ (post.read (axes i)) O ∧ WeightedJetBound J pulse O (post.read (axes i)) axisBill) →
      (∀ i, JetBudget J pulse O (w.point '' w.observations) (χ i ∘ (e.symm : X→M)) cutBill) →
      (∀ i,ContDiffOn ℝ ∞ (cd.phase i) O) → ContDiffOn ℝ ∞ cd.pulsePhase O →
      let frame := realizedRecipeFrame names baseData χ w.C F S weak width height pulse u e.symm w.point valid doors
      JetBudget J nativeScale w.domain w.observations (frame.reader w.C) ((q:ℝ)*((2:ℝ)^J*(1+cutBill)*axisBill)) ∧
        JetBudget J pulse O (w.point '' w.observations)
          (oldError ((st (m+1)).F ∘ (e.symm : X→M)) slope (heldPhysicalArray w frame)) cap := by
  intro data cols height u st bank cd prior post axes valid doors paid rows cuts phase pulsePhase frame
  have seen : w.point '' w.observations⊆O := by
    rintro _ ⟨y,hy,rfl⟩
    exact maps (obs hy)
  let carry := realize_carries data cols F width height pulse u valid doors (m+1)
  have jet (i : Fin q) : JetBudget J pulse O (w.point '' w.observations) (post.read (axes i)) axisBill :=
    ⟨(rows i).1.of_le (by simp), (rows i).2.1,fun j hj x hx => (rows i).2.2 j hj x (seen hx)⟩
  constructor
  · exact actualCompleteFrame_reader w names data χ
      (fun x => pulseK data cols (st m) (x,(pulse:ℝ)⁻¹*data.pulsePhase x)) F S (st (m+1)) carry post e O
      paid.after pulse small maps wd obs strong axisBill cutBill hcut jet cuts
  · exact realizedShapeHistory_fittedBudget w names baseData χ F S weak width slope pulse e he O opened inside
      seen cap valid doors paid.before paid.after paid.old_smooth paid.post_smooth phase pulsePhase paid.shape

end CompleteWindow

#print axioms paid_complete_frame_readings
#print axioms paid_complete_held_history
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
