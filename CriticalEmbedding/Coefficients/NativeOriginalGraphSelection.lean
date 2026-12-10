import CriticalEmbedding.Coefficients.NativeMovingKernelAtlas
import CriticalEmbedding.Coefficients.NativeElectedFourierDebit
import CriticalEmbedding.Coefficients.NativeGlobalThom
import CriticalEmbedding.Coefficients.NativeMaterialPathCoordinates

/-! Election of a single family of original coefficient tables on the
entire slow slab. The retained pair comparison is supplied for each
actual Fourier endpoint and each prescribed radius at the same positive
coupling. The moving kernel atlas and the current graph readings are
both constructed on this elected table. -/

noncomputable section

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd (y : UnitSlow)))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)

/-- Elect one table and one TB01 sphere spray for the same ε, integer
data, Fourier samples, independent radii and original material-pulse
interval. The original deleted-pair comparison is the only remaining
topological input. -/
theorem elect_physical_spray_from_original_comparison (ord : lo≤hi) (hn : 100≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (win : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ η : ℝ,0<η ∧ ∀ ε'∈Ioc 0 η,∃ E : Endp ε',
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0<radius i (y.1,y.2.val)) →
        (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (f := f) «D» raw z m ρ sf θ d ds δ C code ε' y.1 y.2 E.fourier (fun i => radius i (y.1,y.2.val))))) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr) (L : ℝ),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          0<L ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ y : Slo,allFourRankThree (B (y.1,y.2.val))) ∧
          (∀ (k : Marks) (v : Nrm k.1),∃ t : G,‖t‖≤L*‖v‖ ∧
            ∃ Q : (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε' k).ker,
            (Q : Old k.1)=heldProjection «D» raw z m ρ θ d ds δ C code ε' g k (ProbeRetraction.original «D» k.1 t) ∧
            SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε' δ C code f (B (k.1,k.2.2.val)) k Q=v) ∧
          NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε' δ C code (f := f) ord radius B := by
  obtain ⟨a,ha,all⟩ := elect_smooth_from_original_comparison (b := b) («D» := «D»)
    (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds)
    (δ := δ) (C := C) (code := code) (f := f) (seed := seed) (g := g)
    ord hn href imm hf hflag hsite hinner win
  obtain ⟨_,_,a₀,_,ha₀,_,_,_,_,_,works,paid⟩ := win
  refine ⟨min a a₀,lt_min ha ha₀,?_⟩
  intro ε' he
  have e₀ : ε'∈Ioc 0 a₀ := ⟨he.1,he.2.trans (min_le_right _ _)⟩
  obtain ⟨E,fields⟩ := all ε' ⟨he.1,he.2.trans (min_le_left _ _)⟩
  refine ⟨E,?_⟩
  intro radius rad hr compare
  obtain ⟨V,B,L,op,slab,price,smooth,normal,rank,solve⟩ := fields radius rad hr compare
  refine ⟨V,B,L,op,slab,price,smooth,normal,rank,solve,?_⟩
  have hs := (works ε' (by rw [abs_of_pos he.1]; exact e₀.2)).1
  refine physical_ball_of_elected_field «D» raw z m ρ sf θ d ds ε' δ C code ord radius B V
    slab smooth normal rank ?_ hr rad href imm hf hflag hsite hinner hs (fun k => ((paid ε' e₀).2.2.2 k).1.1)
  intro k v
  obtain ⟨_,_,Q,_,hQ⟩ := solve k v
  exact ⟨Q,hQ⟩

#print axioms elect_physical_spray_from_original_comparison

/-- Every prescribed radius uses the same elected endpoint and all
material and pulse marks. Each raw parameter in the certified ball
uses the same smooth coefficient field and actual weak kernel. -/
theorem elect_original_kernel_graphs (ord : lo≤hi) (hn : 100≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (win : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ η : ℝ,0<η ∧ ∀ ε'∈Ioc 0 η,∃ E : Endp ε',
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0<radius i (y.1,y.2.val)) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr) (L : ℝ),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          0<L ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ y : Slo,allFourRankThree (B (y.1,y.2.val))) ∧
          (∀ (k : Marks) (v : Nrm k.1),∃ t : G,‖t‖≤L*‖v‖ ∧
            ∃ Q : (originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε' k).ker,
            (Q : Old k.1)=heldProjection «D» raw z m ρ θ d ds δ C code ε' g k (ProbeRetraction.original «D» k.1 t) ∧
            SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε' δ C code f (B (k.1,k.2.2.val)) k Q=v) ∧
          (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
            (nativeGoodPairArrow (f := f) «D» raw z m ρ sf θ d ds δ C code ε' y.1 y.2 E.fourier
              (fun i => radius i (y.1,y.2.val))))) ∧
          NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε' δ C code (f := f) ord radius B ∧
          NativeMovingKernelAtlas «D» raw z m ρ sf θ d ds ε' δ C code (f := f) ord radius B ∧
          ∃ a : ℝ,0<a ∧ ∀ q∈Metric.ball (0:Raw) a,∀ v : UnitMark,
            (∀ i,seedColumnEnergy ((Ωat B radius ord) q v.1 i)=((Rads radius ord) i v.1)^2) ∧
            (∀ i,3≤Module.finrank ℝ ((Ωat B radius ord) q v.1 i).toLinearMap.range) ∧
            Surjective (SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε' δ C code f
              (fun i => columnCoordinates ((Ωat B radius ord) q v.1 ((sprayLabel n).symm i))) (sprayMark ord v)) ∧
            NativeCurrentKernelGraph «D» raw z m ρ sf θ d ds ε' δ C code (f := f) ord radius B q v := by
  obtain ⟨a,ha,elect⟩ := elect_physical_spray_from_original_comparison (b := b) («D» := «D»)
    (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds)
    (δ := δ) (C := C) (code := code) (f := f) (seed := seed) (g := g)
    ord hn href imm hf hflag hsite hinner win
  obtain ⟨a₁,κ₁,ha₁,_,frames⟩ :=
    NativeExactHeldWindow.optional_frames «D» raw z sf ds b m ρ θ d g lo hi δ C code hn hf hflag hsite hinner win
  obtain ⟨a₂,κ₂,ha₂,hκ₂,cost⟩ :=
    NativeExactHeldWindow.original_optional_floor «D» raw z sf ds b m ρ θ d g lo hi δ C code win
  obtain ⟨_,_,a₃,_,ha₃,_,_,_,_,_,works,paid⟩ := win
  refine ⟨min (min a a₁) (min a₂ a₃),lt_min (lt_min ha ha₁) (lt_min ha₂ ha₃),?_⟩
  intro ε' he
  have left : ε'≤min a a₁ := he.2.trans (min_le_left _ _)
  have right : ε'≤min a₂ a₃ := he.2.trans (min_le_right _ _)
  have h₁ := frames ε' ⟨he.1,left.trans (min_le_right _ _)⟩
  have h₂ := cost ε' (by rw [abs_of_pos he.1]; exact right.trans (min_le_left _ _))
  have h₃ : ε'∈Ioc 0 a₃ := ⟨he.1,right.trans (min_le_right _ _)⟩
  have hsol := (works ε' (by rw [abs_of_pos he.1]; exact h₃.2)).1
  have hh (k : Marks) := ((paid ε' h₃).2.2.2 k).1.1
  obtain ⟨E,fields⟩ := elect ε' ⟨he.1,left.trans (min_le_left _ _)⟩
  refine ⟨E,?_⟩
  intro radius rad hr
  have compare (y : Slo) (k : ℕ) (low : 2≤k) (high : k≤n+2) :
      IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (f := f) «D» raw z m ρ sf θ d ds δ C code ε' y.1 y.2 E.fourier
          (fun i => radius i (y.1,y.2.val)))) :=
    original_native_good_pair_isIso (f := f) «D» raw z m ρ sf θ d ds δ C code ε' y.1 y.2 E.fourier b
      (fun i => radius i (y.1,y.2.val)) g hn (imm y.1) κ₁ h₁ (fun i => hr i y) hf hsol k low high
  obtain ⟨V,B,L,op,slab,price,sm,norm,rank,solve,ball⟩ := fields radius rad hr compare
  refine ⟨V,B,L,op,slab,price,sm,norm,rank,solve,compare,ball,?_,?_⟩
  · refine moving_atlas_of_elected_field «D» raw z m ρ sf θ d ds ε' δ C code g ord (by omega)
      radius B V slab sm norm rank ?_ hr rad href imm hf hflag hsite hinner hsol hh hκ₂ h₂
    intro v w
    obtain ⟨_,_,Q,_,hQ⟩ := solve v w
    exact ⟨Q,hQ⟩
  · exact physical_spray_current_graphs «D» raw z m ρ sf θ d ds ε' δ C code g
      ord (by omega) radius B imm hh hκ₂ h₂ ball

#print axioms elect_original_kernel_graphs

section FourierElection

variable (ord : lo≤hi)
variable (drop : ℕ) (f₀ : «D».Inputs → M → ℝ)
  (t₀ : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
  (sw : Fin 2 → M → ℝ)
local notation "actual" => affineGlobalField «D».atlas f₀ («D».jetCoordinates t₀)
local notation "endpoint" ε' => UniformEndpoint b «D» actual z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)
local notation "pay" ε':arg R:arg B':arg proof:arg => ElectedFourierMeanAt «D» actual z m ρ sf θ d ds ε' δ C code seed ord R B' proof

/-- An original Fourier candidate and its actual held window elect the
base field and graph ball together with the four-part mean of each
rotated table, for every independent smooth radius and every pulse slice. -/
theorem elect_graphs_with_elected_debit
    (candidate : NativeFourierCandidate «D» drop f₀ t₀ b g ρ sf θ sw d ds lo hi C code z m)
    (hn : 100≤n) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (actual j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (win : NativeExactHeldWindow «D» actual z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ η : ℝ,0<η ∧ ∀ ε'∈Ioc 0 η,∃ E : endpoint ε',
      ∀ R : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (R i)) →
        (∀ i (y : Slo),0<R i (y.1,y.2.val)) →
        ∃ (V : Set (M×ℝ)) (B' : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B' V ∧
          (∀ y∈V,∀ i,(∀ u,energyColumnOperator (B' y i) u∈Nrm y.1) ∧ ‖B' y i‖=R i y) ∧
          (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
            (nativeGoodPairArrow (f := f) «D» actual z m ρ sf θ d ds δ C code ε' y.1 y.2 E.fourier
              (fun i => R i (y.1,y.2.val))))) ∧
          ∃ spray' : NativePhysicalSprayAt «D» actual z m ρ sf θ d ds ε' δ C code (f := f) ord R B',
            (pay ε' R B' spray') ∧
            NativeMovingKernelAtlas «D» actual z m ρ sf θ d ds ε' δ C code (f := f) ord R B' ∧
            ∃ a : ℝ,0<a ∧ ∀ q∈Metric.ball (0:Raw) a,∀ v : UnitMark,
              NativeCurrentKernelGraph «D» actual z m ρ sf θ d ds ε' δ C code (f := f) ord R B' q v := by
  obtain ⟨η,hη,choose⟩ := elect_original_kernel_graphs (b := b) («D» := «D»)
    (raw := actual) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds)
    (δ := δ) (C := C) (code := code) (f := f) (seed := seed) (g := g)
    ord hn href imm hf hflag hsite hinner win
  obtain ⟨hn',sep⟩ := candidate.2.2.2.2.2
  refine ⟨η,hη,?_⟩
  intro ε' he
  obtain ⟨E,elect⟩ := choose ε' he
  refine ⟨E,?_⟩
  intro R smooth posR
  obtain ⟨V,B',_,op,slab,_,sm,norm,_,_,comp,sp,atlas,a,ha,current⟩ := elect R smooth posR
  refine ⟨V,B',op,slab,sm,norm,comp,sp,?_,atlas,a,ha,?_⟩
  · intro q pulse ordRatio pRatio tRatio strength pAmp pEnergy
    exact electedFourierTable_mean «D» actual z m ρ sf θ d ds ε' δ C code seed ord R B' sp
      ordRatio pRatio tRatio strength pAmp pEnergy hn' sep q pulse
  · intro q hq v
    exact (current q hq v).2.2.2

#print axioms elect_graphs_with_elected_debit

end FourierElection

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
