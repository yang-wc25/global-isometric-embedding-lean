import CriticalEmbedding.Coefficients.NativeFourDirectionFiber
import CriticalEmbedding.Reference.CriticalSeed
import CriticalEmbedding.Reference.C1Realization

/-! The reference graph and the rotating coefficient fields on its
actual horizontal coordinate. The vertical height is constructed from
the compact manifold and debited on every tangent pair before the
horizontal coordinate is scaled. -/

noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Bundle Manifold Topology Matrix MeasureTheory GlobalEmbedding.Paper CriticalEmbedding.Phase1
open CriticalEmbedding.Reference Stress Continuation Incidence Incidence.OldRows Incidence.MasterGroup
  Incidence.FundedBaseline Incidence.FundedInventory Incidence.FundedGraph Incidence.PhysicalRegister
  DenseFundedCharacters DenseRewrittenFunding FundedInertia
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff MeasureTheory BigOperators Classical AtlasParameterInstances

-- The two half-reserves give the graph a quarter of the original metric.
private theorem criticalGraphQuarter {metric reserve horizontal vertical total : ℝ}
    (balance : reserve = metric - vertical)
    (half : (1/2:ℝ) * metric ≤ reserve)
    (short : (1/2:ℝ) * reserve ≤ reserve - horizontal)
    (decomp : total = horizontal + vertical) :
    (1/4:ℝ) * metric ≤ metric - total := by
  linarith only [balance, half, short, decomp]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Final" => CriticalEmbedding.E (criticalDim n)
local notation "Vert" => CriticalEmbedding.E Q

def FourDirectionData (f : M → Amb) (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (g : Draft.Metric n M) (U : M → Set M) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (ord : lo≤hi) : Prop :=
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f, ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ U c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
          NativeFourDirectionFiber «D» seed r Nmin f₀ t b g old bank w region lo hi C ord inj

/-- Horizontal coordinates of the same point of the dimension-reindexed
critical target. They take the short graph back to the exact map fed
to the sphere spray. -/
def criticalHorizontalRead (h : 7≤n) : Final →L[ℝ] Amb :=
  (graphHorizontal (2*n-1) Q).comp (criticalGraphCoordinates n h).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem criticalHorizontalRead_graph (h : 7≤n) (f : M → Amb) (b : M → Vert) (δ : ℝ) (x : M) :
    criticalHorizontalRead h (criticalGraphCoordinates n h (referenceGraph f b δ x))=f x := by
  change graphHorizontal (2*n-1) Q ((criticalGraphCoordinates n h).symm
    (criticalGraphCoordinates n h (referenceGraph f b δ x)))=f x
  rw [LinearIsometryEquiv.symm_apply_apply,graphHorizontal_referenceGraph]

-- Read the intrinsic distance with the same fiber norm as the height margins.
attribute [local instance 2000] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm

private theorem criticalGraphWithReserve (h₇ : 7≤n)
    (g : Draft.Metric n M) (horizontal : Draft.horizontalStart n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (u : M → Amb) (b₀ : M → CriticalEmbedding.E (2*n+1))
      (t δ cb db : ℝ) (reserve : Draft.Metric n M),0<t ∧ 0<δ ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ IsEmbedding b₀ ∧
      let f := t • u
      let b := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      let F := criticalGraphCoordinates n h₇ ∘ referenceGraph f b δ
      let d := fun x y : M => (riemannianEDist IM x y).toReal
      ContMDiff IM 𝓘(ℝ,Amb) ∞ f ∧ ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x),
        (∀ x,criticalHorizontalRead h₇ (F x)=f x) ∧
        (∀ x,criticalHeightReadout n h₇ (F x)=δ • b x) ∧
        (∀ x v w,reserve.inner x v w=g.inner x v w-δ^2*inducedMetric (I := IM) b x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤reserve.inner x v v) ∧
        ContMDiff IM 𝓘(ℝ,Final) ∞ F ∧ IsClosedEmbedding F ∧
        (∀ x,Injective (mfderiv IM 𝓘(ℝ,Final) F x)) ∧
        (∀ x v,(1/4:ℝ)*g.inner x v v≤g.inner x v v-inducedMetric (I := IM) F x v v) ∧
        Draft.heightMargins (criticalHeightReadout n h₇ ∘ F) d cb db ∧ Draft.heightMargins F d cb db := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨u,hu,du⟩ := horizontal
  obtain ⟨b₀,h₀,embed,db₀⟩ := heightExists_of_compact (n := n) (M := M)
  let j := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1
  let b := j ∘ b₀
  have hb : ContMDiff IM 𝓘(ℝ,Vert) ∞ b := j.toContinuousLinearMap.contMDiff.comp h₀
  have ib : Injective b := j.injective.comp embed.injective
  obtain ⟨δ,hδ,reserve,exactReserve,half⟩ := exists_reserved_height_metric g b hb
  obtain ⟨t,ht,hf,inj,short⟩ := exists_scaled_short_immersion reserve u hu du
  let f := t • u
  let P := referenceGraph f b δ
  let J := criticalGraphCoordinates n h₇
  let F := J ∘ P
  have sm : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((2*n-1)+Q)) ∞ P := contMDiff_referenceGraph hf hb δ
  have top : IsClosedEmbedding P := isClosedEmbedding_referenceGraph hf hb ib hδ.ne'
  have dP (x : M) : Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E ((2*n-1)+Q)) P x) :=
    injective_mfderiv_referenceGraph (hf.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) (inj x) δ
  have smooth : ContMDiff IM 𝓘(ℝ,Final) ∞ F := J.toLinearIsometry.toContinuousLinearMap.contMDiff.comp sm
  obtain ⟨cb,db,hm⟩ := exists_scaled_vertical_heightMargins h₇ g b₀
    (h₀.of_le (by simp)) embed.injective db₀ hδ
  have readHeight : criticalHeightReadout n h₇ ∘ F = (fun x => j (δ • b₀ x)) := by
    funext x
    exact (criticalHeightReadout_graph h₇ f b δ x).trans (map_smul j δ (b₀ x)).symm
  have heightF : Draft.heightMargins (criticalHeightReadout n h₇ ∘ F)
      (fun x y : M => (riemannianEDist IM x y).toReal) cb db :=
    (congrArg (fun H : M → Vert => Draft.heightMargins H
      (fun x y : M => (riemannianEDist IM x y).toReal) cb db) readHeight).mpr hm
  refine ⟨u,b₀,t,δ,cb,db,reserve,ht,hδ,h₀,embed,hf,inj,criticalHorizontalRead_graph h₇ f b δ,
    ?_,exactReserve,half,smooth,smooth.continuous.isClosedEmbedding (J.injective.comp top.injective),?_,?_,
    heightF,heightMargins_of_linear_projection (F := F) (criticalHeightReadout n h₇)
      (criticalHeightReadout_norm_le n h₇) heightF⟩
  · intro x
    exact criticalHeightReadout_graph h₇ f b δ x
  · intro x
    exact injective_mfderiv_linear_isometry J.toLinearIsometry (sm.mdifferentiableAt (by simp)) (dP x)
  · intro x v
    have transport := inducedMetric_linear_isometry (x := x) J.toLinearIsometry
      (sm.mdifferentiableAt (by simp)) v v
    have decomp := inducedMetric_referenceGraph (x := x) (hf.mdifferentiableAt (by simp))
      (hb.mdifferentiableAt (by simp)) δ v v
    exact criticalGraphQuarter (exactReserve x v v) (half x v) (short x v) (transport.trans decomp)

/-- The horizontal start is exactly the reference chapter's R02 input.
It is shared by the differential of the short graph and every
coefficient elected for further correction of that graph. -/
theorem original_four_directions_on_critical_graph (hn : originalFourThreshold≤n)
    (g : Draft.Metric n M) (horizontal : Draft.horizontalStart n M)
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0<lo) (ord : lo≤hi) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans ((le_max_right _ _).trans hn)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (u : M → Amb) (b₀ : M → CriticalEmbedding.E (2*n+1))
      (t δ cb db : ℝ) (reserve : Draft.Metric n M),0<t ∧ 0<δ ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ IsEmbedding b₀ ∧
      let f := t • u
      let b := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      let F := criticalGraphCoordinates n h₇ ∘ referenceGraph f b δ
      let d := fun x y : M => (riemannianEDist IM x y).toReal
      ContMDiff IM 𝓘(ℝ,Amb) ∞ f ∧ ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x),
        (∀ x,criticalHorizontalRead h₇ (F x)=f x) ∧
        (∀ x,criticalHeightReadout n h₇ (F x)=δ • b x) ∧
        (∀ x v w,reserve.inner x v w=g.inner x v w-δ^2*inducedMetric (I := IM) b x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤reserve.inner x v v) ∧
        ContMDiff IM 𝓘(ℝ,Final) ∞ F ∧ IsClosedEmbedding F ∧
        (∀ x,Injective (mfderiv IM 𝓘(ℝ,Final) F x)) ∧
        (∀ x v,(1/4:ℝ)*g.inner x v v≤g.inner x v v-inducedMetric (I := IM) F x v v) ∧
        Draft.heightMargins (criticalHeightReadout n h₇ ∘ F) d cb db ∧ Draft.heightMargins F d cb db ∧
        FourDirectionData f inj g U Nmin lo hi ord := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨u,b₀,t,δ,cb,db,reserve,ht,hδ,h₀,embed,hf,inj,hor,vert,exactReserve,half,
    smooth,closed,injF,quarter,heightF,fullHeight⟩ := criticalGraphWithReserve h₇ g horizontal
  exact ⟨u,b₀,t,δ,cb,db,reserve,ht,hδ,h₀,embed,hf,inj,hor,vert,exactReserve,half,
    smooth,closed,injF,quarter,heightF,fullHeight,
    exists_native_four_directions hn (t • u) hf inj g U hU Nmin lo hi hl ord⟩

#print axioms criticalGraphWithReserve
#print axioms criticalGraphQuarter
#print axioms FourDirectionData
#print axioms criticalHorizontalRead
#print axioms criticalHorizontalRead_graph
#print axioms original_four_directions_on_critical_graph
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
