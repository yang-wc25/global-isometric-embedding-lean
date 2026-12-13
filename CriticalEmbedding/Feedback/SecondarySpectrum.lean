import CriticalEmbedding.Feedback.BlockModes
import CriticalEmbedding.Feedback.ObserverMeanTransfer

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

theorem marked_union_count {κ : Type*} [DecidableEq κ] (s t : Finset κ)
    {h a b u v : ℝ} (pos : 0 < h) (small : h ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : (s.card:ℝ) ≤ a*h^(-u)) (ht : (t.card:ℝ) ≤ b*h^(-v)) :
    ((s ∪ t).card:ℝ) ≤ (a+b)*h^(-max u v) := by
  rw [add_mul]
  have card : ((s ∪ t).card:ℝ) ≤ (s.card:ℝ) + (t.card:ℝ) := by
    exact_mod_cast Finset.card_union_le s t
  exact card.trans (add_le_add
    (hs.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge pos small
      (neg_le_neg (le_max_left u v))) ha))
    (ht.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge pos small
      (neg_le_neg (le_max_right u v))) hb)))

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Row" => κ →₀ ℤ

theorem appended_label_at (V W : Weight) (x : M) (f : Row → Prop)
    (left : ∀ i, x ∈ tsupport (V.weight.realField i) ∪ tsupport (V.weight.imagField i) → f (V.label i))
    (right : ∀ i, x ∈ tsupport (W.weight.realField i) ∪ tsupport (W.weight.imagField i) → f (W.label i)) :
    ∀ i, x ∈ tsupport ((V.appendModes W).weight.realField i) ∪
      tsupport ((V.appendModes W).weight.imagField i) → f ((V.appendModes W).label i) := by
  intro i
  simp only [MixedPhysicalWeight.appendModes]
  cases (Fintype.equivFin (Fin V.weight.count ⊕ Fin W.weight.count)).symm i with
  | inl a => exact left a
  | inr a => exact right a

theorem palette_letter_at (L : Site) (U : Weight) (P : MixedPrimaryCover L U)
    (b : «ι») (O : Set X) (p : Finset κ) (sub : fourierCellPrimaryPalette L U P b O ⊆ p)
    (y : X) (hy : y ∈ O) (i : Fin U.weight.count)
    (active : (L.chart b).symm y ∈ tsupport (U.weight.realField i) ∪ tsupport (U.weight.imagField i)) :
    U.label i ∈ integerPrimaryWords p 1 := by
  classical
  have body := active.elim (fun h ↦ P.realBody i h) (fun h ↦ P.imagBody i h)
  have mem : P.primary i ∈ fourierCellPrimaryPalette L U P b O :=
    Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,body⟩,rfl⟩
  exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters p _).2
    (Or.inr ⟨P.primary i,sub mem,P.label i⟩))

/-- A fresh mode belongs to the second weight by padding its single
letter with zero. Only the old part of that weight uses a quadratic
source. The two primary alphabets can come from different open sets. -/
theorem secondary_grid_source_spectrum (L : Site) (U V W Z : Weight)
    (P : MixedPrimaryCover L U) (Q : MixedPrimaryCover L W)
    (b : «ι») (O A B : Set X) (op : IsOpen O) (inside : O ⊆ (L.chart b).target)
    (first : O ⊆ A) (second : O ⊆ B) (p : Finset κ)
    (old : fourierCellPrimaryPalette L U P b A ⊆ p)
    (fresh : fourierCellPrimaryPalette L W Q b B ⊆ p)
    (prior : L.uses V (L.forcing U U U 0)) (i : Fin 3)
    (third : 2 ≤ i.val → L.uses Z (L.forcing U (V.appendModes W) U 1)) :
    ∀ y ∈ O, ∀ u v, IntegerTableOn p (i.val+2) (L.forcing U (V.appendModes W) Z i b u v y) := by
  let T := V.appendModes W
  let k := fun «D» : Weight ↦ «D».carriers (L.phase b) (L.wavelength b)
  have one (y : X) (hy : y ∈ O) (u : X) : IntegerVelocityWordsAt (k U) p 1 (L.chart b) y u :=
    grid_velocities L U p 1 b y (palette_letter_at L U P b A p old y (first hy)) u
  have two (y : X) (hy : y ∈ O) (u : X) : IntegerVelocityWordsAt (k T) p 2 (L.chart b) y u := by
    refine grid_velocities L T p 2 b y (appended_label_at V W ((L.chart b).symm y)
      (fun l ↦ l ∈ integerPrimaryWords p 2) ?_ ?_) u
    · exact grid_returned_label L V U U U 0 p b O (prior b O op inside)
        one (fun absurd ↦ by omega) (fun absurd ↦ by omega) y hy
    · intro a active
      have hw := palette_letter_at L W Q b B p fresh y (second hy) a active
      simpa only [add_zero] using integerPrimaryWords_add hw (integerPrimaryWords_zero_mem p 1)
  have three (hi : 2 ≤ i.val) (y : X) (hy : y ∈ O) (u : X) :
      IntegerVelocityWordsAt (k Z) p 3 (L.chart b) y u :=
    grid_velocities L Z p 3 b y
      (grid_returned_label L Z U T U 1 p b O (third hi b O op inside)
        one (fun _ ↦ two) (fun absurd ↦ by omega) y hy) u
  intro y hy u v
  fin_cases i
  · exact (physicalGram_integerTableOn (k U) (k U) p 1 1 _ y u v (one y hy u) (one y hy v)).neg
  · exact ((physicalGram_integerTableOn (k U) (k T) p 1 2 _ y u v (one y hy u) (two y hy v)).add
      (physicalGram_integerTableOn (k T) (k U) p 2 1 _ y u v (two y hy u) (one y hy v))).neg
  · exact (quartic_physical_integer_word_tables (k U) (k T) (k Z) p _ y u v
      (one y hy) (two y hy) (three (by decide) y hy)).2.2

def secondaryObservedPalette (L : Site) {U W : Weight}
    (P : MixedPrimaryCover L U) (Q : MixedPrimaryCover L W) (b : «ι») (z : X) : Finset κ :=
  integerObservedPrimaries L.chart P.source P.body P.primary b z ∪
    integerObservedPrimaries L.chart Q.source Q.body Q.primary b z

/-- This spectrum holds on a neighbourhood with the palette frozen at
its centre. Thus the same bound applies on supports of folded sources,
including points where the coefficient itself vanishes. -/
theorem secondary_local_spectrum (L : Site) (U V W Z : Weight)
    (P : MixedPrimaryCover L U) (Q : MixedPrimaryCover L W)
    (prior : L.uses V (L.forcing U U U 0)) (i : Fin 3)
    (third : 2 ≤ i.val → L.uses Z (L.forcing U (V.appendModes W) U 1))
    (b : «ι») (z : X) (hz : z ∈ (L.chart b).target) :
    ∃ O : Set X, IsOpen O ∧ O ⊆ (L.chart b).target ∧ z ∈ O ∧
      ∀ y ∈ O, ∀ u v, IntegerTableOn (secondaryObservedPalette L P Q b z)
        (i.val+2) (L.forcing U (V.appendModes W) Z i b u v y) := by
  classical
  obtain ⟨A,oa,sa,za,ra⟩ := exists_local_primary_palette L U P b z hz
  obtain ⟨B,ob,_,zb,rb⟩ := exists_local_primary_palette L W Q b z hz
  refine ⟨A ∩ B,oa.inter ob,inter_subset_left.trans sa,⟨za,zb⟩,?_⟩
  refine secondary_grid_source_spectrum L U V W Z P Q b (A ∩ B) A B (oa.inter ob)
    (inter_subset_left.trans sa) inter_subset_left inter_subset_right _ ?_ ?_ prior i third
  · intro l hl
    obtain ⟨a,eq,body⟩ := ra l hl
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,body⟩,eq⟩))
  · intro l hl
    obtain ⟨a,eq,body⟩ := rb l hl
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,body⟩,eq⟩))

theorem selected_secondary_word_common_point (L : Site) (U V W Z : Weight)
    (P : MixedPrimaryCover L U) (Q : MixedPrimaryCover L W)
    (prior : L.uses V (L.forcing U U U 0)) (i : Fin 3)
    (third : 2 ≤ i.val → L.uses Z (L.forcing U (V.appendModes W) U 1))
    (b : «ι») (alphabet : Finset κ) (K : Set X) (inside : K ⊆ (L.chart b).target)
    (l : Row) (selected : l ∈ selectedReturnWordSet alphabet (i.val+2) K
      (L.forcing U (V.appendModes W) Z i b)) :
    ∃ z ∈ K, l ∈ integerPrimaryWords (secondaryObservedPalette L P Q b z) (i.val+2) ∧
      ∀ j ∈ l.support,
        (∃ a, P.primary a = j ∧ (L.chart b).symm z ∈ (L.chart (P.source a)).symm '' P.body a) ∨
        (∃ a, Q.primary a = j ∧ (L.chart b).symm z ∈ (L.chart (Q.source a)).symm '' Q.body a) := by
  classical
  obtain ⟨_,_,_,z,hz,u,v,active⟩ := selectedReturnWordSet_spec selected
  obtain ⟨O,_,_,mem,spec⟩ := secondary_local_spectrum L U V W Z P Q prior i third b z (inside hz)
  let pal := secondaryObservedPalette L P Q b z
  have word : l ∈ integerPrimaryWords pal (i.val+2) := by
    by_contra absent
    have opposite : -l ∉ integerPrimaryWords pal (i.val+2) := fun yes ↦
      absent (by simpa only [neg_neg] using integerPrimaryWords_neg yes)
    obtain ⟨p₁,q₁⟩ := spec z mem u v _ absent
    obtain ⟨p₂,q₂⟩ := spec z mem u v _ opposite
    have present := (foldedIntegerSource_ne_zero_iff _ _).1 active
    simp [p₁,p₂,q₁,q₂] at present
  refine ⟨z,hz,word,?_⟩
  intro j hj
  have h : j ∈ secondaryObservedPalette L P Q b z := (integerPrimaryWords_support_mass word).1 hj
  rcases Finset.mem_union.mp h with left | right
  · obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp left
    exact Or.inl ⟨a,eq,(Finset.mem_filter.mp ha).2⟩
  · obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp right
    exact Or.inr ⟨a,eq,(Finset.mem_filter.mp ha).2⟩

/-- The count uses the sum of rates and the larger of the two overlap
losses. No factor of the number of fine cells in a coarse cell occurs. -/
theorem secondary_observed_word_count (L : Site) {U W : Weight}
    (P : MixedPrimaryCover L U) (Q : MixedPrimaryCover L W) (b : «ι») (z : X)
    (hz : z ∈ L.obs b) (k : ℕ) :
    ((integerPrimaryWords (secondaryObservedPalette L P Q b z) k).card:ℝ) ≤
      (1+2*((P.countRate:ℝ)+Q.countRate))^k*L.amplitude^(-((k:ℝ)*max (P.loss:ℝ) (Q.loss:ℝ))) := by
  refine integerWords_count_of_overlap _ k L.positive L.small (add_nonneg P.countRate.2 Q.countRate.2)
    (le_max_of_le_left P.loss.2) ?_
  have count {«D» : Weight} (R : MixedPrimaryCover L «D») :
      ((integerObservedPrimaries L.chart R.source R.body R.primary b z).card:ℝ) ≤
        (R.countRate:ℝ)*L.amplitude^(-(R.loss:ℝ)) := by
    apply le_trans _ (R.count b z hz)
    exact_mod_cast integerObservedPrimaries_card L.chart R.source R.body R.primary b z
  exact marked_union_count _ _ L.positive L.small P.countRate.2 Q.countRate.2 (count P) (count Q)

#print axioms secondary_grid_source_spectrum
#print axioms secondary_local_spectrum
#print axioms selected_secondary_word_common_point
#print axioms secondary_observed_word_count

end CriticalEmbedding.Convergence
end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem registered_zero_scalar_jet {n k : ℕ} {f : CriticalEmbedding.E n → ℝ}
    {z : CriticalEmbedding.E n} {δ fee : ℝ} (vanish : ∀ y, f y = 0) (pos : 0 ≤ fee) :
    Nonempty (QuarticComponentJet f z k δ fee) := by
  have zero : f = 0 := funext vanish
  rw [zero]
  refine ⟨⟨univ,isOpen_univ,mem_univ z,contDiffWithinAt_const,?_⟩⟩
  rw [iteratedFDerivWithin_zero,Pi.zero_apply,norm_zero,mul_zero]
  exact pos

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}

open Installation.NativeAccelerationJets GlobalEmbedding.Paper.SymmetricSquareNorms
local notation "Weight" => MixedPhysicalWeight (ℕ⊕ℕ) n M

/-- The right side of the finite row system retains all three ordered
contributions. The unknown is a single functional on the normal frame.
No smooth dependence of that functional is required. -/
def RegisteredFourthRowFits (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ) (U V Z : Weight)
    (a : L) (z : X) (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (row : S →L[ℝ] CriticalEmbedding.E h) : Prop :=
  let live := site.withMaterialPhases phase wave
  let b := nativeSlotBasis n
  let G := fun P Q : Weight ↦ P.observedGram Q (live.phase a) (live.wavelength a) (site.chart a) z
  ∃ c : StrongDual ℝ (CriticalEmbedding.E h), ∀ i j : Fin n,
    c (row (tensor.symm (symmetricSquareProduct X (b i) (b j)))) =
      -(G U Z (b i) (b j) + G Z U (b i) (b j) + G V V (b i) (b j))

theorem RegisteredFourthRowFits.annihilates
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
    {U V Z : Weight} {a : L} {z : X}
    (N : NormalMeanChart S h site.G (site.chart a) site.slope) (hz : z ∈ N.domain)
    (fit : RegisteredFourthRowFits site phase wave U V Z a z N.stress (N.row z)) :
    ∀ q ∈ (N.row z).ker,
      N.readGlobalMeanTensor (mixedFourthZeroTensor (site.withMaterialPhases phase wave) U V Z) z q = 0 := by
  obtain ⟨c,slots⟩ := fit
  let T := mixedFourthZeroTensor (site.withMaterialPhases phase wave) U V Z
  let b := nativeSlotBasis n
  have eq : N.readGlobalMeanTensor T z = c.comp (N.row z) := by
    apply N.nativeSlotMap_injective
    funext i
    exact (N.readGlobalMeanTensor_slot T z (b i.1) (b i.2)).trans
      ((mixed_fourth_zero_tensor_mean site phase wave U V Z a z (b i.1) (b i.2)
        (N.inside hz)).trans (slots i.1 i.2).symm)
  intro q hq
  have zero : N.row z q = 0 := hq
  change N.readGlobalMeanTensor T z q = 0
  rw [eq,ContinuousLinearMap.comp_apply,zero,map_zero]

/-- Only the finitely many native slots on the active part of the
partition have to be solved. The canonical right inverse supplies the
smooth mean, while the identical zero residual pays every derivative. -/
theorem ReachedGaussianPartition.registered_fourth_mean_of_slots
    [DecidableEq L] {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (stage m : ℕ) (cost : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (J : ℕ) (B K t : ℝ) (positive : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    (thin : Real.sqrt (site.amplitude^(blockExponent stage)) ≤ t/128)
    (fine : blockExponent stage ≤ site.exponent)
    (inside : ∀ a, site.obs a ⊆ CenteredGaussianMenu.sourceInterior site a) :
    let T := mixedFourthZeroTensor (site.withMaterialPhases phase wave) U V Z
    let A₀ := (site.amplitude^(blockExponent stage))^(-3:ℝ)*site.amplitude^(-(blockExponent stage/32))
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) 2
    let v : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let price := registeredFourthFieldPrice h (grade+3) tensor site.atlas
      ⟨site.window,site.closed,site.inside⟩ B K 1
    grade+3 ≤ J →
    ((grade+3:ℕ):ℝ)*price*site.amplitude^(1/40:ℝ) ≤ (cost.meanMovement 2:ℝ) →
    ∀ bill : ℝ, bill ≤ 1 →
    (∀ a z, z ∈ site.obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart a).target ∧
      ForcingJet (quarticFeedbackSourceOrder m (nativeGridFeedbackDepth n stage) 2) v O {z}
        (A₀⁻¹ • chartTensorField (site.chart a) T.val) bill) →
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
    (∀ i : ↥E₀.labels, ∀ x : M, E₀.part i x ≠ 0 →
      let a := owner i.val
      let y := site.chart a x
      RegisteredFourthRowFits site phase wave U V Z a y tensor ((R i.val).normal.row y)) →
    Nonempty (CommonGridFourthNormalMeans cost site phase wave stage m U V Z) := by
  intro T A₀ grade v price high gate bill cheap jets smooth slots
  refine E₀.registered_fourth_mean_of_kernel R phase wave stage m cost U V Z J B K t
    positive bumps rows thin fine inside high gate bill cheap jets smooth ?_
  intro a z _ k _ u w
  refine registered_zero_scalar_jet ?_ (mul_nonneg
    (mul_nonneg (cost.meanError 2).property (Real.rpow_nonneg site.positive.le _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  intro y
  refine Finset.sum_eq_zero (fun j _ ↦ ?_)
  let i := (Fintype.equivFin ↥E₀.labels).symm j
  let «D» := registeredOwnerChart R E₀ i
  refine masked_normalKernelRead_zero «D» T (E₀.part i) ?_ (site.chart a) y u w
  intro x hx
  have live := E₀.subordinate i (subset_tsupport (E₀.part i : M → ℝ) hx)
  have room : site.chart (owner i.val) x ∈ (R i.val).active :=
    ((E₀.buffer i.val).2
      (Metric.closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le)
        (Metric.ball_subset_closedBall live.2))).1
  have mem : site.chart (owner i.val) x ∈ «D».domain := room
  refine ⟨mem,RegisteredFourthRowFits.annihilates «D» mem ?_⟩
  have same : «D».stress = tensor := (R i.val).tensor_eq
  rw [same]
  exact slots i x hx

#print axioms RegisteredFourthRowFits.annihilates
#print axioms ReachedGaussianPartition.registered_fourth_mean_of_slots

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology

local notation "Key" => (ℕ ⊕ ℕ)
local notation "Row" => (Key →₀ ℤ)

/-- Count signed letters in the previously unused half of the register. -/
def secondaryRegisterCharge : Row →+ ℤ where
  toFun m := m.sum (fun j k ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ k) j)
  map_zero' := by simp
  map_add' m k := Finsupp.sum_add_index'
    (fun j ↦ by cases j <;> rfl) (fun j a b ↦ by cases j <;> simp)

def secondaryRegisterLabel {N : ℕ} (i : Fin N) : Row := Finsupp.single (.inr i.val) 1

theorem secondaryRegisterCharge_primary {N : ℕ} (i : Fin N) :
    secondaryRegisterCharge (sampledPrimaryLabel i) = 0 := by
  simp [secondaryRegisterCharge,sampledPrimaryLabel]

theorem secondaryRegisterCharge_secondary {N : ℕ} (i : Fin N) :
    secondaryRegisterCharge (secondaryRegisterLabel i) = 1 := by
  simp [secondaryRegisterCharge,secondaryRegisterLabel]

variable {M «ι» : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key «ι» n M

private theorem carrierTable_eq_of_phase {W : QuarticWeight n M}
    (A B : WeightCarrierTable W) (phase : ∀ i z, A.phase i z = B.phase i z) : A = B := by
  cases A with
  | mk a ha =>
    cases B with
    | mk b hb =>
      have eq : a = b := funext (fun i ↦ funext (phase i))
      subst b
      rfl

/-- Swapping the register changes the phases and labels together.
The two velocities and both resonance tests are compared before summing. -/
theorem secondary_register_gram (W : QuarticWeight n M) (φ : Key → X → ℝ) (wave : Key → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    let B : Weight := ⟨W,secondaryRegisterLabel⟩
    let A : Weight := ⟨W,sampledPrimaryLabel⟩
    B.observedGram B φ wave e z u v =
      A.observedGram A (φ ∘ Sum.swap) (wave ∘ Sum.swap) e z u v := by
  intro B A
  let s : Key ↪ Key := (Equiv.sumComm ℕ ℕ).toEmbedding
  let f : Row →+ Row := Finsupp.embDomain.addMonoidHom s
  have inj : Injective f := Finsupp.embDomain_injective s
  have swap (i : Fin W.count) : secondaryRegisterLabel i = (sampledPrimaryLabel i).embDomain s := by
    simp [secondaryRegisterLabel,sampledPrimaryLabel,s]
  have table : WeightCarrierTable.integer W secondaryRegisterLabel φ wave =
      WeightCarrierTable.integer W sampledPrimaryLabel (φ ∘ Sum.swap) (wave ∘ Sum.swap) := by
    apply carrierTable_eq_of_phase
    intro i x
    change materialIntegerPhase (secondaryRegisterLabel i) φ wave x =
      materialIntegerPhase (sampledPrimaryLabel i) (φ ∘ Sum.swap) (wave ∘ Sum.swap) x
    rw [swap]
    unfold materialIntegerPhase
    rw [Finsupp.prod_embDomain] <;> rfl
  let ka := A.carriers (φ ∘ Sum.swap) (wave ∘ Sum.swap)
  let kb := B.carriers φ wave
  have slot (i : Option (Fin W.count)) : kb.slotLabel i = f (ka.slotLabel i) := by
    cases i with
    | none => exact (map_zero f).symm
    | some i => exact swap i
  change formalTrigMean (physicalGramCoefficients kb kb e z u v) =
    formalTrigMean (physicalGramCoefficients ka ka e z u v)
  rw [fourth_gram_resonant_slots,fourth_gram_resonant_slots]
  have vel (x : X) (i : Option (Fin W.count)) :
      realVelocityCoefficients (WeightCarrierTable.integer B.weight B.label φ wave) e z x i =
      realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label
        (φ ∘ Sum.swap) (wave ∘ Sum.swap)) e z x i :=
    congrArg (fun T : WeightCarrierTable W ↦ realVelocityCoefficients T e z x i) table
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [slot,vel,inj.eq_iff,←map_add f,map_eq_zero_iff f inj]

theorem secondary_gram_misses (P Q : Weight) (φ : Key → X → ℝ) (wave : Key → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) (m : Row)
    (different : ∀ a b,
      realVelocityCoefficients (WeightCarrierTable.integer P.weight P.label φ wave) e z u a ≠ 0 →
      realVelocityCoefficients (WeightCarrierTable.integer Q.weight Q.label φ wave) e z v b ≠ 0 →
      let l := secondaryRegisterCharge ((P.carriers φ wave).slotLabel a)
      let r := secondaryRegisterCharge ((Q.carriers φ wave).slotLabel b)
      secondaryRegisterCharge m ≠ l-r ∧ secondaryRegisterCharge m ≠ l+r) :
    let g := physicalGramCoefficients (P.carriers φ wave) (Q.carriers φ wave) e z u v
    g.1 m = 0 ∧ g.2 m = 0 := by
  intro g
  refine physicalGram_zero_of_no_resonance (P.carriers φ wave) (Q.carriers φ wave) e z u v m ?_
  intro a b ha hb
  have miss := different a b ha hb
  constructor
  · intro eq
    exact miss.1 ((congrArg secondaryRegisterCharge eq).trans (map_sub secondaryRegisterCharge _ _))
  · intro eq
    exact miss.2 ((congrArg secondaryRegisterCharge eq).trans (map_add secondaryRegisterCharge _ _))

theorem primary_slot_uncharged (U : Weight) (old : ∀ j, secondaryRegisterCharge (U.label j) = 0)
    (φ : Key → X → ℝ) (wave : Key → ℝ) (a : Option (Fin U.weight.count)) :
    secondaryRegisterCharge ((U.carriers φ wave).slotLabel a) = 0 := by
  cases a with
  | none => exact map_zero secondaryRegisterCharge
  | some j => exact old j

theorem selected_quadratic_uncharged (L : Site) (U : Weight)
    (old : ∀ j, secondaryRegisterCharge (U.label j) = 0)
    (b : «ι») (P : Finset Key) (O : Set X) (m : Row)
    (selected : m ∈ selectedReturnWordSet P 2 O (L.forcing U U U 0 b)) :
    secondaryRegisterCharge m = 0 := by
  by_contra bad
  obtain ⟨_,_,_,z,_,u,v,active⟩ := selectedReturnWordSet_spec selected
  let k := U.carriers (L.phase b) (L.wavelength b)
  let g := physicalGramCoefficients k k (L.chart b) z u v
  have vanish (l : Row) (hl : secondaryRegisterCharge l ≠ 0) : g.1 l = 0 ∧ g.2 l = 0 := by
    refine secondary_gram_misses U U (L.phase b) (L.wavelength b) (L.chart b) z u v l ?_
    intro i j _ _
    simp only [primary_slot_uncharged U old,sub_zero,add_zero]
    exact ⟨hl,hl⟩
  obtain ⟨p,q⟩ := vanish m bad
  obtain ⟨r,s⟩ := vanish (-m) (by rw [map_neg]; exact neg_ne_zero.mpr bad)
  change foldedIntegerSource (-g) m ≠ 0 at active
  have present := (foldedIntegerSource_ne_zero_iff _ _).1 active
  simp [p,q,r,s] at present

/-- Every selected mixed cubic word retains a new letter, even when two
opposite old letters could have cancelled at a later stage. -/
theorem selected_mixed_cubic_charged (L : Site) (U W : Weight)
    (old : ∀ j, secondaryRegisterCharge (U.label j) = 0)
    (fresh : ∀ j, secondaryRegisterCharge (W.label j) ≠ 0)
    (zero : W.weight.mean = 0) (b : «ι») (P : Finset Key) (O : Set X) (m : Row)
    (selected : m ∈ selectedReturnWordSet P 3 O (L.forcing U W U 1 b)) :
    secondaryRegisterCharge m ≠ 0 := by
  intro bad
  obtain ⟨_,_,_,z,_,u,v,active⟩ := selectedReturnWordSet_spec selected
  let φ := L.phase b
  let w := L.wavelength b
  let k := fun A : Weight ↦ A.carriers φ w
  let g := fun A B : Weight ↦ physicalGramCoefficients (k A) (k B) (L.chart b) z u v
  have new (x : X) (j : Option (Fin W.weight.count))
      (hit : realVelocityCoefficients (WeightCarrierTable.integer W.weight W.label φ w)
        (L.chart b) z x j ≠ 0) : secondaryRegisterCharge ((W.carriers φ w).slotLabel j) ≠ 0 := by
    cases j with
    | none => exact (hit (realVelocityCoefficients_none_of_zero_mean _ zero (L.chart b) z x)).elim
    | some j => exact fresh j
  have first (l : Row) (hl : secondaryRegisterCharge l = 0) :
      (g U W).1 l = 0 ∧ (g U W).2 l = 0 := by
    refine secondary_gram_misses U W φ w (L.chart b) z u v l ?_
    intro i j _ hit
    have ne := new v j hit
    simp only [primary_slot_uncharged U old,hl,zero_sub,zero_add]
    exact ⟨(neg_ne_zero.mpr ne).symm,ne.symm⟩
  have second (l : Row) (hl : secondaryRegisterCharge l = 0) :
      (g W U).1 l = 0 ∧ (g W U).2 l = 0 := by
    refine secondary_gram_misses W U φ w (L.chart b) z u v l ?_
    intro i j hit _
    have ne := new u i hit
    simp only [primary_slot_uncharged U old,hl,sub_zero,add_zero]
    exact ⟨ne.symm,ne.symm⟩
  have opposite : secondaryRegisterCharge (-m) = 0 := by rw [map_neg,bad,neg_zero]
  obtain ⟨p,q⟩ := first m bad
  obtain ⟨r,s⟩ := first (-m) opposite
  obtain ⟨t,d⟩ := second m bad
  obtain ⟨f,h⟩ := second (-m) opposite
  change foldedIntegerSource (-(g U W + g W U)) m ≠ 0 at active
  have present := (foldedIntegerSource_ne_zero_iff _ _).1 active
  simp [p,q,r,s,t,d,f,h] at present

#print axioms secondary_register_gram
#print axioms selected_quadratic_uncharged
#print axioms selected_mixed_cubic_charged
end CriticalEmbedding.Convergence
end
