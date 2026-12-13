import CriticalEmbedding.Feedback.CrossChartRows
import CriticalEmbedding.Feedback.HarmonicModeBill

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
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000
open GaussianPrimary Metric
open scoped MeasureTheory
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
section RegisteredJoinedSlot
open Metric GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference SignedPencils.P04 Endpoint.InvoicePrimitives GlobalEmbedding.Upgrade
open SliceCoordinates Incidence.ActualCopies DirectedMasterFunding Matrix
open scoped AtlasParameterInstances TensorProduct ComplexConjugate InnerProductSpace
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
variable [DecidableEq L]
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option maxHeartbeats 42000000
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000
set_option maxRecDepth 18000

section RegisteredQuadraticTotals
open scoped Classical

variable {Cut : Type*} [Fintype Cut] {W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M}
  {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
  (G : RegisteredGridSpectrum site W W W 0 Cut)

local notation "oneRow" => (fun a : Fin G.count => (mixedGridLabel G.labels a).support.card ≤ 1)
local notation "cellAt" => mixedGridCell G.labels
local notation "tagAt" => mixedGridLabel G.labels

/-- An entry is charged at an observation only if one of its actual fees
is nonzero. The test includes every derivative order of the stage. -/
abbrev registeredQuadraticActive (m : ℕ) (D₀ : QuarticComponentData n L G.count)
    (b : L) (z : X) : Finset (Fin G.count) :=
  Finset.univ.filter fun a => oneRow a ∧
    (D₀.packetValue b z a ≠ 0 ∨ ∃ k ≤ m, D₀.packetError b z k a ≠ 0)

private theorem registered_active_cap {I : Type*} (A : Finset I) (f : I → ℝ) (B : ℝ)
    (nn : 0 ≤ B) (paid : ∀ a ∈ A, (A.card:ℝ)*f a ≤ B) : ∑ a ∈ A, f a ≤ B := by
  rcases A.eq_empty_or_nonempty with eq | ne
  · simpa only [eq,Finset.sum_empty] using nn
  have positive : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ne
  apply le_of_mul_le_mul_left _ positive
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (g:=fun _ => B) paid).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

/-- The second-order room bill with the common square-root weight
cancelled. The equivalence gives the exact residual amount at each
observation. The separate estimate is a sufficient per-row test. -/
theorem registered_quadratic_active_bill (m : ℕ) (D₀ : QuarticComponentData n L G.count) :
    let A := registeredQuadraticActive G m D₀
    let move := site.amplitude^(-(1:ℝ)/40)*site.δ^(-(3:ℝ)/2)
    let last := site.amplitude^(9/8:ℝ)
    let bill := quarticModeBill site (0:Fin 3).succ m D₀ oneRow
    (bill ↔ ∀ b z, z ∈ site.obs b →
      (∑ a ∈ A b z, D₀.packetValue b z a) ≤ move ∧
        ∀ k ≤ m, (∑ a ∈ A b z, D₀.packetError b z k a) ≤ last) ∧
    ((∀ b z, z ∈ site.obs b → ∀ a ∈ A b z,
      ((A b z).card:ℝ)*D₀.packetValue b z a ≤ move ∧
      ∀ k ≤ m, ((A b z).card:ℝ)*D₀.packetError b z k a ≤ last) → bill) := by
  intro A move last bill
  have pos := site.positive
  have width : 0 < site.δ := Real.rpow_pos_of_pos pos _
  have mpos : 0 ≤ move := mul_nonneg (Real.rpow_nonneg pos.le _) (Real.rpow_nonneg width.le _)
  have lpos : 0 ≤ last := Real.rpow_nonneg pos.le _
  have cost : site.amplitude^(((((0:Fin 3).succ.val:ℝ)+1)/2)-1/40)*
      site.δ^(-3*((0:Fin 3).succ.val:ℝ)/2) = site.amplitude * move := by
    unfold move
    rw [← mul_assoc]
    have base : site.amplitude * site.amplitude^(-(1:ℝ)/40) =
        site.amplitude^(1+ -(1:ℝ)/40) := by rw [Real.rpow_add pos,Real.rpow_one]
    rw [base]
    change site.amplitude^((((1:ℕ):ℝ)+1)/2-1/40)*site.δ^(-3*((1:ℕ):ℝ)/2) = _
    norm_num
  have residual : site.amplitude^(2+1/8:ℝ) = site.amplitude*last := by
    unfold last
    rw [show (2+1/8:ℝ) = 1+9/8 by norm_num,Real.rpow_add pos,Real.rpow_one]
  have cancel (u v : ℝ) : site.amplitude*u ≤ site.amplitude*v ↔ u ≤ v :=
    ⟨fun h => le_of_mul_le_mul_left h pos,fun h => mul_le_mul_of_nonneg_left h pos.le⟩
  have paid : bill ↔ ∀ b z, z ∈ site.obs b →
      (∑ a ∈ A b z, D₀.packetValue b z a) ≤ move ∧
        ∀ k ≤ m, (∑ a ∈ A b z, D₀.packetError b z k a) ≤ last := by
    unfold bill quarticModeBill
    refine forall_congr' fun b => forall_congr' fun z => forall_congr' fun _ => ?_
    have same (f : Fin G.count → ℝ) (hit : ∀ a, oneRow a → f a ≠ 0 → a ∈ A b z) :
        (∑ a ∈ A b z, f a) = ∑ a with oneRow a, f a := by
      refine Finset.sum_subset ?_ ?_
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.1⟩
      · intro a ha gone
        exact Classical.byContradiction fun ne => gone (hit a (Finset.mem_filter.mp ha).2 ne)
    have moveEq := same (D₀.packetValue b z) (fun a ha ne =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,Or.inl ne⟩)
    have sq : (Real.sqrt site.amplitude)^((0:Fin 3).succ.val+1) = site.amplitude :=
      Real.sq_sqrt pos.le
    simp only [sq,cost,residual,moveEq,cancel]
    refine and_congr Iff.rfl (forall_congr' fun k => forall_congr' fun hk => ?_)
    have errEq := same (D₀.packetError b z k) (fun a ha ne =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,Or.inr ⟨k,hk,ne⟩⟩)
    rw [errEq]
  refine ⟨paid,fun cap => paid.mpr ?_⟩
  intro b z hz
  exact ⟨registered_active_cap _ _ _ mpos (fun a ha => (cap b z hz a ha).1),
    fun k hk => registered_active_cap _ _ _ lpos (fun a ha => (cap b z hz a ha).2 k hk)⟩

#print axioms registered_quadratic_active_bill

local notation "doubleAt" => (fun t : Fin W.weight.count =>
  Finsupp.single (Sum.inl t.val : Key) (2:ℤ))
local notation "matchesAt" => (fun c t (a : Fin G.count) =>
  cellAt a = c ∧ (tagAt a = doubleAt t ∨ tagAt a = -(doubleAt t)))

private theorem registered_double_key {a : Fin G.count} {t : Fin W.weight.count}
    (orient : tagAt a = doubleAt t ∨ tagAt a = -(doubleAt t)) :
    Sum.inl t.val ∈ (tagAt a).support := by
  apply Finsupp.mem_support_iff.mpr
  rcases orient with eq|eq <;> rw [eq] <;> simp

private theorem registered_pair_unique {a : Fin G.count} {t u : Fin W.weight.count}
    (first : tagAt a = doubleAt t ∨ tagAt a = -(doubleAt t))
    (second : tagAt a = doubleAt u ∨ tagAt a = -(doubleAt u)) : t = u := by
  by_contra diff
  have ne : (Sum.inl t.val : Key) ≠ Sum.inl u.val := fun eq => diff (Fin.ext (Sum.inl.inj eq))
  have nz := Finsupp.mem_support_iff.mp (registered_double_key G (a:=a) (t:=t) first)
  rcases second with eq|eq <;> rw [eq] at nz <;> simp [Finsupp.single_eq_of_ne ne] at nz

/-- Every selected double has a physical point common to this very
partition mask and the body of its uniquely named primary slot. -/
theorem registered_pair_contact (cover : MixedPrimaryCover site W)
    (named : ∀ t, W.label t = Finsupp.single (Sum.inl t.val) 1)
    (c : Cut) (t : Fin W.weight.count)
    (inside : G.body c ⊆ (site.chart (G.origin c)).target)
    (back : (site.chart (G.origin c)).symm '' G.body c ⊆ tsupport (G.partition c))
    (used : ∃ a, matchesAt c t a) :
    (tsupport (G.partition c) ∩ ((site.chart (cover.source t)).symm '' cover.body t)).Nonempty := by
  obtain ⟨a,cell,orient⟩ := used
  have sel : tagAt a ∈ selectedReturnWordSet (G.palette c) 2 (G.body c)
      (site.forcing W W W 0 (G.origin c)) := by
    rw [← cell]
    exact (mixedGridIndex G.labels a).2.property
  obtain ⟨z,hz,read⟩ := selected_word_common_primary_point site W W W 0 cover
    (G.origin c) (G.palette c) (G.body c) inside (by simp) (by simp) (tagAt a) sel
  obtain ⟨u,eq,body⟩ := read _ (registered_double_key G (a:=a) (t:=t) orient)
  have unique : u = t := by
    have key : cover.primary u = Sum.inl u.val := by
      by_contra ne
      have value : W.label u (Sum.inl u.val) = 1 := by rw [named,Finsupp.single_eq_same]
      rcases cover.label u with h|h <;> rw [h,Finsupp.single_eq_of_ne (Ne.symm ne)] at value <;>
        norm_num at value
    exact Fin.ext (Sum.inl.inj (key.symm.trans eq))
  subst u
  exact ⟨_,back ⟨z,hz,rfl⟩,body⟩

#print axioms registered_pair_contact

private abbrev registeredPairEntry (o : L → X) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (m : ℕ) (D₀ : QuarticComponentData n L G.count) (a : Fin G.count) (P : QuarticModeField n M) :=
  let c := cellAt a
  let e := site.chart (G.origin c)
  let center := nativeGridCenter (o (G.origin c)) mesh (index c)
  G.reads D₀ a ∧
  D₀.ModeReady site.chart site.obs site.reference site.σ site.δ m a P ∧
  RegisteredCutoffMode e center (materialGridRadius n mesh) P ∧
  (∀ b y, y ∈ site.obs b → NativePacketBound (site.chart b) y (m+2) site.δ
    P.imagField (D₀.packetValue b y a)) ∧
  (∀ b y, y ∈ site.obs b → 0 ≤ D₀.packetValue b y a ∧ ∀ k ≤ m, 0 ≤ D₀.packetError b y k a) ∧
  ∀ b y, (site.chart b).symm y ∉ tsupport (G.partition c) ∪ (tsupport P.realField ∪ tsupport P.imagField) →
    D₀.packetValue b y a = 0 ∧ ∀ k ≤ m, D₀.packetError b y k a = 0

private abbrev registeredPairTotal (o : L → X) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (m : ℕ) (clock : Fin W.weight.count → ℝ)
    (witness : Cut → Fin W.weight.count → QuarticComponentData n L G.count → QuarticModeField n M → Prop) :=
  ∃ (data : QuarticComponentData n L G.count) (fields : Fin G.count → QuarticModeField n M),
  (∀ a, oneRow a → registeredPairEntry G o mesh index m data a (fields a)) ∧
  (∀ c t, (∃ a, matchesAt c t a) →
    ∃ (D₀ : QuarticComponentData n L G.count) (mode : QuarticModeField n M), witness c t D₀ mode ∧
    ∀ a, oneRow a → matchesAt c t a →
    data.wavelength a = clock t ∧ (∀ b y, data.packetValue b y a = D₀.packetValue b y a ∧
      ∀ k, data.packetError b y k a = D₀.packetError b y k a) ∧
    fields a = if tagAt a = doubleAt t then mode else mode.registered_neg_imag) ∧
  (∀ a, oneRow a →
    tsupport (fields a).realField ∪ tsupport (fields a).imagField ⊆
      (site.chart (G.origin (cellAt a))).symm ''
        closedBall (nativeGridCenter (o (G.origin (cellAt a))) mesh (index (cellAt a)))
          (materialGridRadius n mesh)) ∧
  let A := registeredQuadraticActive G m data
  (∀ b z, z ∈ site.obs b →
    let cuts := (A b z).image (cellAt)
    (A b z).card ≤ ∑ c ∈ cuts, 2*(G.palette c).card ∧
    ∀ c ∈ cuts, (tsupport (G.partition c)).Nonempty ∧
      site.chart (G.origin c) ((site.chart b).symm z) ∈
        closedBall (nativeGridCenter (o (G.origin c)) mesh (index c)) (materialGridRadius n mesh)) ∧
  ((∀ b z, z ∈ site.obs b → ∀ a ∈ A b z,
    ((A b z).card:ℝ)*data.packetValue b z a ≤ site.amplitude^(-(1:ℝ)/40)*site.δ^(-(3:ℝ)/2) ∧
    ∀ k ≤ m, ((A b z).card:ℝ)*data.packetError b z k a ≤ site.amplitude^(9/8:ℝ)) →
      quarticModeBill site (0:Fin 3).succ m data oneRow)

private theorem registered_pair_collect (cover : MixedPrimaryCover site W)
    (zero : W.weight.mean = 0) (named : ∀ t, W.label t = Finsupp.single (Sum.inl t.val) 1)
    (o : L → X) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (m : ℕ) (clock : Fin W.weight.count → ℝ)
    (witness : Cut → Fin W.weight.count → QuarticComponentData n L G.count → QuarticModeField n M → Prop)
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (mask : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (fits : 2*materialGridRadius n mesh ≤ site.atlas.radius)
    (buy : ∀ c t, (∃ a, matchesAt c t a) →
      (tsupport (G.partition c) ∩ ((site.chart (cover.source t)).symm '' cover.body t)).Nonempty →
      ∃ (data : QuarticComponentData n L G.count) (mode : QuarticModeField n M),
      witness c t data mode ∧ ∀ a, matchesAt c t a → data.wavelength a = clock t ∧
        registeredPairEntry G o mesh index m data a
          (if tagAt a = doubleAt t then mode else mode.registered_neg_imag)) :
    registeredPairTotal G o mesh index m clock witness := by
  classical
  let e := fun c => site.chart (G.origin c)
  let center := fun c => nativeGridCenter (o (G.origin c)) mesh (index c)
  let box := fun c => closedBall (center c) (materialGridRadius n mesh)
  have back (c : Cut) : (e c).symm '' G.body c = tsupport (G.partition c) := by
    rw [body,mask]
    exact physicalGridSourceBody_inverse_image site o mesh (G.origin c) (index c)
  have whole (c : Cut) : G.body c ⊆ box c := by
    rw [body]
    exact (physicalGridSourceBody_ball site o mesh (G.origin c) (index c)).trans ball_subset_closedBall
  have target (c : Cut) (nonempty : (G.body c).Nonempty) : box c ⊆ (e c).target := by
    rw [body] at nonempty
    exact (physicalGrid_closedBall_observed site o mesh (G.origin c) (index c) nonempty fits).trans
      (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff (G.origin c)) _ _)
  have used (a : Fin G.count) : (G.body (cellAt a)).Nonempty := by
    have selected : tagAt a ∈ selectedReturnWordSet (G.palette (cellAt a)) 2 (G.body (cellAt a))
      (site.forcing W W W 0 (G.origin (cellAt a))) := (mixedGridIndex G.labels a).2.property
    obtain ⟨_,_,_,z,hz,_⟩ := selectedReturnWordSet_spec selected
    exact ⟨z,hz⟩
  have src (a : Fin G.count) : G.body (cellAt a) ⊆ (e (cellAt a)).target :=
    (whole _).trans (target _ (used a))
  let blank : QuarticComponentData n L G.count := ⟨0,0,0,0,0,0,0⟩
  let emptyMode : QuarticModeField n M := registeredHarmonicMode 0 0 contMDiff_const
  have paired (c : Cut) (t : Fin W.weight.count) :
      ∃ (data : QuarticComponentData n L G.count) (mode : QuarticModeField n M),
      (∃ a, matchesAt c t a) → witness c t data mode ∧ ∀ a, matchesAt c t a → data.wavelength a = clock t ∧
        registeredPairEntry G o mesh index m data a
          (if tagAt a = doubleAt t then mode else mode.registered_neg_imag) := by
    by_cases has : ∃ a, matchesAt c t a
    · have inside : G.body c ⊆ (e c).target := by
        obtain ⟨a,eq,_⟩ := has
        rw [← eq]
        exact src a
      obtain ⟨D₀,P,ok⟩ := buy c t has (registered_pair_contact G cover named c t inside
        (fun _ h => (back c) ▸ h) has)
      exact ⟨D₀,P,fun _ => ok⟩
    exact ⟨blank,emptyMode,fun h => False.elim (has h)⟩
  choose values modes valid using paired
  have chooseSlot (a : Fin G.count) (ha : oneRow a) :
      ∃ t, matchesAt (cellAt a) t a := by
    obtain ⟨t,_,orient,_⟩ := G.quadratic_double_slot cover zero named a ha (src a)
    exact ⟨t,rfl,orient⟩
  let which := fun a ha => (chooseSlot a ha).choose
  let srcData := fun a => if h : oneRow a then values (cellAt a) (which a h) else blank
  let fields := fun a => if h : oneRow a then
    (if tagAt a = doubleAt (which a h) then modes (cellAt a) (which a h)
     else (modes (cellAt a) (which a h)).registered_neg_imag) else emptyMode
  let data : QuarticComponentData n L G.count :=
    { wavelength := fun a => (srcData a).wavelength a
      carrier := fun b a => (srcData a).carrier b a
      principal := fun b a => (srcData a).principal b a
      meanValue := 0
      packetValue := fun b z a => (srcData a).packetValue b z a
      meanError := 0
      packetError := fun b z k a => (srcData a).packetError b z k a }
  have entry (a : Fin G.count) (ha : oneRow a) :
      registeredPairEntry G o mesh index m data a (fields a) := by
    have row : registeredPairEntry G o mesh index m (srcData a) a (fields a) := by
      dsimp only [srcData,fields]
      rw [dif_pos ha,dif_pos ha]
      exact ((valid (cellAt a) (which a ha) ⟨a,(chooseSlot a ha).choose_spec⟩).2 a
        (chooseSlot a ha).choose_spec).2
    exact ⟨row.1,row.2.1,row.2.2⟩
  have placed (a : Fin G.count) (ha : oneRow a) :
      tsupport (fields a).realField ∪ tsupport (fields a).imagField ⊆
        (e (cellAt a)).symm '' box (cellAt a) :=
    registered_cutoff_mode_support _ _ _ _ (target _ (used a)) (entry a ha).2.2.1
  refine ⟨data,fields,entry,?_,placed,?_⟩
  · intro c t has
    refine ⟨values c t,modes c t,(valid c t has).1,?_⟩
    intro a ha hit
    have eq : which a ha = t :=
      registered_pair_unique G (a:=a) (t:=which a ha) (u:=t) (chooseSlot a ha).choose_spec.2 hit.2
    dsimp only [data,srcData,fields]
    rw [dif_pos ha,dif_pos ha,eq,hit.1]
    exact ⟨((valid c t has).2 a hit).1,fun _ _ => ⟨rfl,fun _ => rfl⟩,rfl⟩
  intro A
  refine ⟨?_,(registered_quadratic_active_bill G m data).2⟩
  intro b z hz cuts
  have one (a) (ha : a ∈ A b z) : oneRow a := (Finset.mem_filter.mp ha).2.1
  refine ⟨G.quadratic_single_count cover zero _ cuts one (fun a ha => Finset.mem_image_of_mem _ ha),?_⟩
  intro c hc
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
  have primary : tsupport (G.partition (cellAt a)) ⊆ (e (cellAt a)).symm '' box (cellAt a) := by
    rw [← back]
    exact image_mono (whole _)
  have point : (site.chart b).symm z ∈ (e (cellAt a)).symm '' box (cellAt a) := by
    by_contra no
    have off := (entry a (one a ha)).2.2.2.2.2 b z
      (fun h => no (union_subset primary (placed a (one a ha)) h))
    rcases (Finset.mem_filter.mp ha).2.2 with nonzero | ⟨k,hk,nonzero⟩
    · exact nonzero off.1
    · exact nonzero (off.2 k hk)
  obtain ⟨y,hy,eq⟩ := point
  refine ⟨?_,?_⟩
  · rw [← back]
    exact (used a).image _
  · rw [← eq,(e (cellAt a)).right_inv (target _ (used a) hy)]
    exact hy

/-- Uniform overlap of the enlarged *closed* native balls. This number
is independent of the amplitude, the grid origins and the total box. -/
def registeredClosedMultiplicity (n : ℕ) (charts : ℕ) : ℝ :=
  (charts:ℝ) * (2*(Real.sqrt (n:ℝ)+1)+5)^n

theorem registered_quadratic_closed_count
    (o : L → X) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,index c)))
    (cover : MixedPrimaryCover site W)
    (palettes : ∀ x : M, ∃ P : Finset Key,
      (P.card:ℝ) ≤ cover.countRate*site.amplitude^(-(cover.loss:ℝ)) ∧
      ∀ t, x ∈ tsupport (G.partition t) → G.palette t ⊆ P)
    (A : Finset (Fin G.count)) (x : M) :
    let cuts := A.image (cellAt)
    A.card ≤ ∑ c ∈ cuts, 2*(G.palette c).card →
    (∀ c ∈ cuts, (tsupport (G.partition c)).Nonempty ∧
      site.chart (G.origin c) x ∈ closedBall
        (nativeGridCenter (o (G.origin c)) mesh (index c)) (materialGridRadius n mesh)) →
    let B := registeredClosedMultiplicity n (Fintype.card L)
    (cuts.card:ℝ) ≤ B ∧ (A.card:ℝ) ≤ (B*2*cover.countRate)*site.amplitude^(-(cover.loss:ℝ)) := by
  intro cuts count hit B
  let coord := fun l : L => (fun j => ((mesh:ℝ)⁻¹ • (site.chart l x - o l)) j)
  have cells : (cuts.card:ℝ) ≤ B := by
    apply primary_grid_card_of_real_coordinate_bounds cuts G.origin index distinct coord
      (show 0 ≤ Real.sqrt (n:ℝ)+1 by positivity)
    intro c hc
    apply primaryGrid_coordinate_bound (o (G.origin c)) (site.chart (G.origin c) x) mesh (index c)
    intro j
    have h := (hit c hc).2
    rw [mem_closedBall,dist_eq_norm,materialGridRadius,mul_comm (Real.sqrt (n:ℝ)+1)] at h
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le
      (site.chart (G.origin c) x - nativeGridCenter (o (G.origin c)) mesh (index c)) j).trans h
  refine ⟨cells,?_⟩
  let bound := (cover.countRate:ℝ)*site.amplitude^(-(cover.loss:ℝ))
  have each (c) (hc : c ∈ cuts) : ((G.palette c).card:ℝ) ≤ bound := by
    obtain ⟨p,hp⟩ := (hit c hc).1
    obtain ⟨P,price,incl⟩ := palettes p
    exact (Nat.cast_le.mpr (Finset.card_le_card (incl c hp))).trans price
  have nn : 0 ≤ bound := mul_nonneg cover.countRate.2 (Real.rpow_nonneg site.positive.le _)
  calc
    _ ≤ ∑ c ∈ cuts, (2:ℝ)*((G.palette c).card:ℝ) := by exact_mod_cast count
    _ ≤ ∑ _c ∈ cuts, (2:ℝ)*bound := Finset.sum_le_sum fun c hc =>
      mul_le_mul_of_nonneg_left (each c hc) (by norm_num)
    _ = (cuts.card:ℝ)*(2*bound) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ B*(2*bound) := mul_le_mul_of_nonneg_right cells (by positivity)
    _ = _ := by unfold bound; ring

#print axioms registered_quadratic_closed_count

/-- Both charged bands admit the finest observation width, so neither
chart transfer incurs a derivative loss from a change of scale. -/
theorem registered_quadratic_width {a E y : ℝ} (ha : 0 < a) (small : a ≤ 1)
    (fine : y ≤ E) : a^E ≤ (Real.sqrt (a^y))^2 := by
  rw [Real.sq_sqrt (Real.rpow_nonneg ha.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge ha small fine

def registeredQuadraticTransfer (T : ℝ) (m : ℕ) : ℝ :=
  |packetTransitionPrice T (m+2)| + ∑ k ∈ Finset.range (m+1), |packetTransportPrice T k|

private theorem registered_raw_transfer {a E v r s K speed total T : ℝ}
    (m : ℕ) (pos : 0 < a) (fine : a^E ≤ v)
    (left : 0 ≤ speed) (right : 0 ≤ total)
    (real : speed ≤ K*a^(-r)) (err : total ≤ K*a^s) :
    let P := registeredQuadraticTransfer T m
    packetTransitionPrice T (m+2) * ((max 1 (a^E/v))^(m+2) *
      ((max 1 (v/v))^(m+3)*speed/v)) ≤ (P*K)*a^(-r-E) ∧
    ∀ k ≤ m, packetTransportPrice T k * (max 1 ((a^E/v)^k) * total) ≤ (P*K)*a^s := by
  intro P
  have width := Real.rpow_pos_of_pos pos E
  have pv := width.trans_le fine
  have narrow : a^E/v ≤ 1 := (div_le_one pv).mpr fine
  have np : 0 ≤ P := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  constructor
  · have ht : packetTransitionPrice T (m+2) ≤ P :=
      (le_abs_self _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    rw [max_eq_left narrow, div_self pv.ne', max_self, one_pow, one_pow, one_mul, one_mul]
    have ratio : speed/v ≤ K*a^(-r)/a^E :=
      (div_le_div_of_nonneg_left left width fine).trans (div_le_div_of_nonneg_right real width.le)
    apply (mul_le_mul ht ratio (div_nonneg left pv.le) np).trans_eq
    rw [Real.rpow_sub pos]
    ring
  intro k hk
  have ht : packetTransportPrice T k ≤ P := (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun i => |packetTransportPrice T i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
      (le_add_of_nonneg_left (abs_nonneg _)))
  rw [max_eq_left (pow_le_one₀ (div_nonneg width.le pv.le) narrow : (a^E/v)^k ≤ 1),one_mul]
  exact (mul_le_mul ht err right np).trans_eq (mul_assoc P K _).symm

/-- The loss on the count has to be paid once. The raw speed is the
velocity at the actual wavelength, before division by that wavelength.
The second allowance concerns the untransported strain defect. -/
def registeredQuadraticSlack (E loss r s : ℝ) : ℝ :=
  min (E/2+1/40-loss-r) (s-loss-9/8)

/-- A uniform raw price need only grow more slowly than the available
movement power. A positive residual gain pays any fixed transfer and
overlap constants. In particular no such constants depend on the box. -/
theorem registered_quadratic_power_sums {I : Type*} (A : Finset I)
    (value : I → ℝ) (error : ℕ → I → ℝ)
    (m : ℕ) (a E N loss K T r s : ℝ) (pos : 0 < a) (small : a ≤ 1)
    (nk : 0 ≤ K) (count : (A.card:ℝ) ≤ N*a^(-loss))
    (sources : ∀ i ∈ A, ∃ v speed total : ℝ, a^E ≤ v ∧ 0 ≤ speed ∧ 0 ≤ total ∧
      speed ≤ K*a^(-r) ∧ total ≤ K*a^s ∧
      (value i = 0 ∧ ∀ k ≤ m, error k i = 0 ∨
       value i = packetTransitionPrice T (m+2) * ((max 1 (a^E/v))^(m+2) *
         ((max 1 (v/v))^(m+3)*speed/v)) ∧
       ∀ k ≤ m, error k i = packetTransportPrice T k * (max 1 ((a^E/v)^k) * total))) :
    let C := N*(registeredQuadraticTransfer T m*K)
    let gap := registeredQuadraticSlack E loss r s
    (∑ i ∈ A, value i) ≤ C*a^(-loss-r-E) ∧
    (∀ k ≤ m, (∑ i ∈ A, error k i) ≤ C*a^(s-loss)) ∧
    (0 < gap → a ≤ registeredQuadraticCeiling C gap →
      (∑ i ∈ A, value i) ≤ a^(-(1:ℝ)/40)*(a^E)^(-(3:ℝ)/2) ∧
      ∀ k ≤ m, (∑ i ∈ A, error k i) ≤ a^(9/8:ℝ)) := by
  intro C gap
  let P := registeredQuadraticTransfer T m*K
  have np : 0 ≤ P := mul_nonneg (add_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)) nk
  have rows (i : I) (hi : i ∈ A) :
      value i ≤ P*a^(-r-E) ∧ ∀ k ≤ m, error k i ≤ P*a^s := by
    obtain ⟨v,speed,total,fine,ns,nt,paid,defect,off | live⟩ := sources i hi
    · exact ⟨off.1.trans_le (mul_nonneg np (Real.rpow_nonneg pos.le _)),
        fun k hk => (off.2 k hk).trans_le (mul_nonneg np (Real.rpow_nonneg pos.le _))⟩
    have bounds := registered_raw_transfer (T:=T) m pos fine ns nt paid defect
    exact ⟨live.1.trans_le bounds.1,fun k hk => (live.2 k hk).trans_le (bounds.2 k hk)⟩
  have sum (f : I → ℝ) (y : ℝ) (le : ∀ i ∈ A, f i ≤ P*a^y) :
      (∑ i ∈ A, f i) ≤ C*a^(-loss+y) := by
    calc
      _ ≤ ∑ _i ∈ A, P*a^y := Finset.sum_le_sum le
      _ = (A.card:ℝ)*(P*a^y) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ N*a^(-loss)*(P*a^y) :=
        mul_le_mul_of_nonneg_right count (mul_nonneg np (Real.rpow_nonneg pos.le _))
      _ = _ := by
        change _ = N*P*a^(-loss+y)
        rw [Real.rpow_add pos]
        ring
  have move := sum value (-r-E) fun i hi => (rows i hi).1
  rw [show -loss+(-r-E) = -loss-r-E by ring] at move
  have tail (k : ℕ) (hk : k ≤ m) : (∑ i ∈ A, error k i) ≤ C*a^(s-loss) := by
    rw [show s-loss = -loss+s by ring]
    exact sum (error k) s fun i hi => (rows i hi).2 k hk
  refine ⟨move,tail,?_⟩
  intro strict tiny
  have g₁ : gap ≤ E/2+1/40-loss-r := min_le_left _ _
  have g₂ : gap ≤ s-loss-9/8 := min_le_right _ _
  constructor
  · rw [← Real.rpow_mul pos.le,← Real.rpow_add pos]
    exact move.trans (registered_quadratic_discount pos small strict tiny (by linarith only [g₁]))
  · intro k hk
    exact (tail k hk).trans (registered_quadratic_discount pos small strict tiny (by linarith only [g₂]))

#print axioms registered_quadratic_ceiling_pos
#print axioms registered_quadratic_power_sums

/-- The fourth inventory line of the very same parameter election
reserves four copies of the primary count. One copy suffices here. -/
theorem registered_quadratic_elected_margin
    {J F : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (stage m : ℕ) (R : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (count : ℝ≥0) (cover : MixedPrimaryCover site W) :
    let P := nativeGridFeedbackParameters (κ:=Key) («ι»:=L) (q:=q) (M:=M)
      j dual basis stage m R cost count
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
    let gap := registeredQuadraticSlack site.exponent cover.loss (1/64) (73/64)
    (cover.loss:ℝ) ≤ 1/640 ∧ 1/128 ≤ gap ∧
    ∀ C, (1+|C|)^(-(128:ℝ)) ≤ registeredQuadraticCeiling C gap := by
  intro P price gap
  let inventory := nativeGridParameterLoss (κ:=Key) («ι»:=L) (q:=q) (M:=M)
    j dual basis stage m R cost count
  let book := prepaidGridBook (κ:=Key) («ι»:=L) (q:=q) (M:=M)
    j dual basis m (nativeGridFeedbackDepth n stage) R cost count
  have funded := physicalSamplingParameters_fee n stage Finset.univ inventory (Finset.mem_univ (2 : Fin 3))
  change (4*(cost.primaryCount.loss:ℝ)+((book.1 2).loss:ℝ))*(P.β+P.η) ≤ 1/160 at funded
  have extra := mul_nonneg (book.1 2).loss.property (add_nonneg P.beta_pos.le P.eta_pos.le)
  have low : (cover.loss:ℝ) ≤ 1/640 := by nlinarith only [price,funded,extra]
  have g : 1/128 ≤ gap := by
    unfold gap registeredQuadraticSlack
    exact le_min (by linarith only [low,site.exponent_nonneg]) (by linarith only [low])
  refine ⟨low,g,?_⟩
  intro C
  have strict : 0 < gap := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/128) g
  unfold registeredQuadraticCeiling
  have base : 0 < 1+|C| := by positivity
  rw [Real.rpow_def_of_pos base,Real.rpow_def_of_pos base]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ strict).mpr (by linarith only [g]))
    (Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg C))))

#print axioms registered_quadratic_elected_margin

/-- Recover the two untransported numbers from the very same purchase.
The zero case covers observations outside the carrier and mask. -/
def registeredPairInvoice (m : ℕ) (T v speed total : ℝ)
    (raw : QuarticComponentData n L G.count) (c : Cut) (t : Fin W.weight.count) : Prop :=
  0 ≤ speed ∧ 0 ≤ total ∧ ∀ a, matchesAt c t a → ∀ b z,
    (raw.packetValue b z a = 0 ∧ ∀ k ≤ m, raw.packetError b z k a = 0) ∨
    (raw.packetValue b z a = packetTransitionPrice T (m+2) *
      ((max 1 (site.δ/v))^(m+2)*((max 1 (v/v))^(m+3)*speed/v)) ∧
    ∀ k ≤ m, raw.packetError b z k a =
      packetTransportPrice T k * (max 1 ((site.δ/v)^k) * total))

/-- Both fees have the same support test in the actual paired solve. -/
theorem registered_pair_invoice (m : ℕ) (T v speed total : ℝ)
    (raw : QuarticComponentData n L G.count) (c : Cut) (t : Fin W.weight.count)
    (liveAt : L → X → Fin G.count → Prop) [∀ b z, DecidablePred (liveAt b z)]
    (ns : 0 ≤ speed) (nt : 0 ≤ total)
    (move : raw.packetValue = fun b z a => if liveAt b z a then packetTransitionPrice T (m+2) *
      ((max 1 (site.δ/v))^(m+2)*((max 1 (v/v))^(m+3)*speed/v)) else 0)
    (tail : raw.packetError = fun b z k a => if liveAt b z a then
      packetTransportPrice T k * (max 1 ((site.δ/v)^k) * total) else 0) :
    registeredPairInvoice G m T v speed total raw c t := by
  refine ⟨ns,nt,?_⟩
  intro a _ b z
  rw [move,tail]
  by_cases present : liveAt b z a
  · exact Or.inr ⟨if_pos present,fun _ _ => if_pos present⟩
  · exact Or.inl ⟨if_neg present,fun _ _ => if_neg present⟩

#print axioms registered_pair_invoice

/-- The finite maximum uses one item for each cell and primary slot,
regardless of how many signs are selected. The inserted zero covers
the empty grid. -/
def registeredRawMaximum {I : Type*} [Fintype I] (a r s : ℝ) (speed total : I → ℝ) : ℝ :=
  let f := fun i => max (speed i/a^(-r)) (total i/a^s)
  let S := insert 0 (Finset.univ.image f)
  S.max' (by exact ⟨0,Finset.mem_insert_self _ _⟩)

theorem registered_raw_maximum_le {I : Type*} [Fintype I] {a : ℝ} (pos : 0 < a)
    (r s : ℝ) (speed total : I → ℝ) (K : ℝ) :
    registeredRawMaximum a r s speed total ≤ K ↔
      0 ≤ K ∧ ∀ i, speed i ≤ K*a^(-r) ∧ total i ≤ K*a^s := by
  let f := fun i => max (speed i/a^(-r)) (total i/a^s)
  let S := insert 0 (Finset.univ.image f)
  have ne : S.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  change S.max' ne ≤ K ↔ _
  have one (i : I) : f i ≤ K ↔ speed i ≤ K*a^(-r) ∧ total i ≤ K*a^s := by
    unfold f
    rw [max_le_iff,div_le_iff₀ (Real.rpow_pos_of_pos pos _),div_le_iff₀ (Real.rpow_pos_of_pos pos _)]
  constructor
  · intro h
    refine ⟨(Finset.le_max' S 0 (Finset.mem_insert_self _ _)).trans h,fun i => (one i).mp ?_⟩
    exact (Finset.le_max' S (f i) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem f (Finset.mem_univ i)))).trans h
  rintro ⟨nn,cap⟩
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hit
  · exact nn
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hit
  exact (one i).mpr (cap i)

#print axioms registered_raw_maximum_le

/-- This uses the paired purchase and the closed-ball count from
`exists_registered_quadratic_total`. The only numerical read from a
purchase is its two exact tariff formulae. No uniform bound on them is
assumed. The final implication is conditional on the explicit ceiling
for the chosen grid, so no uniformity in the amplitude is inferred. -/
theorem registered_quadratic_billed
    (o : L → X) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,index c)))
    (cover : MixedPrimaryCover site W) (zero : W.weight.mean = 0)
    (named : ∀ t, W.label t = Finsupp.single (Sum.inl t.val) 1)
    (inside : ∀ c, G.body c ⊆ (site.chart (G.origin c)).target)
    (palettes : ∀ x : M, ∃ P : Finset Key,
      (P.card:ℝ) ≤ cover.countRate*site.amplitude^(-(cover.loss:ℝ)) ∧
      ∀ t, x ∈ tsupport (G.partition t) → G.palette t ⊆ P)
    (m : ℕ) (clock : Fin W.weight.count → ℝ) (fine : ∀ t, site.δ ≤ clock t)
    (witness : Cut → Fin W.weight.count → QuarticComponentData n L G.count → QuarticModeField n M → Prop)
    (data : QuarticComponentData n L G.count) (fields : Fin G.count → QuarticModeField n M)
    (paired : ∀ c t, (∃ a, matchesAt c t a) →
      ∃ (D₀ : QuarticComponentData n L G.count) (mode : QuarticModeField n M), witness c t D₀ mode ∧
      ∀ a, oneRow a → matchesAt c t a →
      data.wavelength a = clock t ∧ (∀ b y, data.packetValue b y a = D₀.packetValue b y a ∧
        ∀ k, data.packetError b y k a = D₀.packetError b y k a) ∧
      fields a = if tagAt a = doubleAt t then mode else mode.registered_neg_imag)
    (located : ∀ b z, z ∈ site.obs b →
      let A := registeredQuadraticActive G m data b z
      let cuts := A.image (cellAt)
      A.card ≤ ∑ c ∈ cuts, 2*(G.palette c).card ∧
      ∀ c ∈ cuts, (tsupport (G.partition c)).Nonempty ∧
        site.chart (G.origin c) ((site.chart b).symm z) ∈
          closedBall (nativeGridCenter (o (G.origin c)) mesh (index c)) (materialGridRadius n mesh))
    (decode : ∀ c t D₀ mode, witness c t D₀ mode → ∃ speed total,
      registeredPairInvoice G m (site.transition m) (clock t) speed total D₀ c t) :
    let A := registeredQuadraticActive G m data
    let N := registeredClosedMultiplicity n (Fintype.card L)*2*cover.countRate
    let loss := (cover.loss:ℝ)
    let h₀ := site.amplitude
    (∀ b z, z ∈ site.obs b → ((A b z).card:ℝ) ≤ N*h₀^(-loss)) ∧
    ∃ speed total : Cut × Fin W.weight.count → ℝ,
    (∀ c t, ((¬ ∃ a, matchesAt c t a) → speed (c,t) = 0 ∧ total (c,t) = 0) ∧
      ((∃ a, matchesAt c t a) →
      ∃ (D₀ : QuarticComponentData n L G.count) (mode : QuarticModeField n M), witness c t D₀ mode ∧
      registeredPairInvoice G m (site.transition m) (clock t) (speed (c,t)) (total (c,t)) D₀ c t ∧
      ∀ a, oneRow a → matchesAt c t a →
      data.wavelength a = clock t ∧ (∀ b y, data.packetValue b y a = D₀.packetValue b y a ∧
        ∀ k, data.packetError b y k a = D₀.packetError b y k a) ∧
      fields a = if tagAt a = doubleAt t then mode else mode.registered_neg_imag)) ∧
    ∀ r s : ℝ,
    let K := registeredRawMaximum h₀ r s speed total
    let C := N*(registeredQuadraticTransfer (site.transition m) m*K)
    let gap := registeredQuadraticSlack site.exponent loss r s
    (∀ b z, z ∈ site.obs b →
      (∑ a ∈ A b z, data.packetValue b z a) ≤ C*h₀^(-loss-r-site.exponent) ∧
      ∀ k ≤ m, (∑ a ∈ A b z, data.packetError b z k a) ≤ C*h₀^(s-loss)) ∧
    (0 < gap → h₀ ≤ registeredQuadraticCeiling C gap →
      quarticModeBill site (0:Fin 3).succ m data oneRow) := by
  intro A N loss h₀
  have count (b z) (hz : z ∈ site.obs b) : ((A b z).card:ℝ) ≤ N*h₀^(-loss) :=
    (registered_quadratic_closed_count G o mesh index distinct cover palettes
      (A b z) ((site.chart b).symm z) (located b z hz).1 (located b z hz).2).2
  refine ⟨count,?_⟩
  have select (c : Cut) (t : Fin W.weight.count) :
      ∃ speed total : ℝ, ((¬ ∃ a, matchesAt c t a) → speed = 0 ∧ total = 0) ∧
        ((∃ a, matchesAt c t a) →
        ∃ (D₀ : QuarticComponentData n L G.count) (mode : QuarticModeField n M), witness c t D₀ mode ∧
        registeredPairInvoice G m (site.transition m) (clock t) speed total D₀ c t ∧
        ∀ a, oneRow a → matchesAt c t a →
        data.wavelength a = clock t ∧ (∀ b y, data.packetValue b y a = D₀.packetValue b y a ∧
          ∀ k, data.packetError b y k a = D₀.packetError b y k a) ∧
        fields a = if tagAt a = doubleAt t then mode else mode.registered_neg_imag) := by
    by_cases used : ∃ a, matchesAt c t a
    · obtain ⟨D₀,mode,w,diagonal⟩ := paired c t used
      obtain ⟨speed,total,paid⟩ := decode c t D₀ mode w
      exact ⟨speed,total,fun h => False.elim (h used),fun _ => ⟨D₀,mode,w,paid,diagonal⟩⟩
    exact ⟨0,0,fun _ => ⟨rfl,rfl⟩,fun h => False.elim (used h)⟩
  choose S₀ E₀ vacant selected using select
  let speed := Function.uncurry S₀
  let total := Function.uncurry E₀
  refine ⟨speed,total,fun c t => ⟨vacant c t,selected c t⟩,?_⟩
  intro r s K C gap
  have caps := (registered_raw_maximum_le site.positive r s speed total K).mp le_rfl
  have sums (b z) (hz : z ∈ site.obs b) :
      (∑ a ∈ A b z, data.packetValue b z a) ≤ C*h₀^(-loss-r-site.exponent) ∧
      (∀ k ≤ m, (∑ a ∈ A b z, data.packetError b z k a) ≤ C*h₀^(s-loss)) ∧
      (0 < gap → h₀ ≤ registeredQuadraticCeiling C gap →
        (∑ a ∈ A b z, data.packetValue b z a) ≤ h₀^(-(1:ℝ)/40)*site.δ^(-(3:ℝ)/2) ∧
        ∀ k ≤ m, (∑ a ∈ A b z, data.packetError b z k a) ≤ h₀^(9/8:ℝ)) := by
    refine registered_quadratic_power_sums (A b z) (data.packetValue b z) (data.packetError b z)
      m h₀ site.exponent N loss K (site.transition m) r s site.positive site.small caps.1 (count b z hz) ?_
    intro a ha
    have one : oneRow a := (Finset.mem_filter.mp ha).2.1
    obtain ⟨t,_,dir,_⟩ := G.quadratic_double_slot cover zero named a one (inside _)
    let c := cellAt a
    have matchRow : matchesAt c t a := ⟨rfl,dir⟩
    obtain ⟨D₀,mode,w,paid,diag⟩ := selected c t ⟨a,matchRow⟩
    have eq := (diag a one matchRow).2.1 b z
    refine ⟨clock t,speed (c,t),total (c,t),fine t,paid.1,paid.2.1,
      (caps.2 (c,t)).1,(caps.2 (c,t)).2,?_⟩
    rcases paid.2.2 a matchRow b z with off | live
    · exact Or.inl ⟨eq.1.trans off.1,fun k hk => (eq.2 k).trans (off.2 k hk)⟩
    · exact Or.inr ⟨eq.1.trans live.1,fun k hk => (eq.2 k).trans (live.2 k hk)⟩
  refine ⟨fun b z hz => ⟨(sums b z hz).1,(sums b z hz).2.1⟩,?_⟩
  intro strict tiny
  exact (registered_quadratic_active_bill G m data).1.mpr
    (fun b z hz => (sums b z hz).2.2 strict tiny)

#print axioms registered_quadratic_billed

end RegisteredQuadraticTotals

/-- Diagonal placement of every selected quadratic single-letter row.
The witness records the shared physical purchase, including both signs and
the exact tariffs from which the diagonal entries were read. -/
abbrev RegisteredQuadraticTotalAt
    (floor cap : ℝ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) : Prop :=
    ∃ fee : ℕ → ℕ → ℝ,
    (∀ k l, 0 ≤ fee k l) ∧
    ∀ grade depth : ℕ,
    let m := quarticFeedbackBase grade depth 0
    ∀ J₀ : ℕ, m+4 ≤ J₀ →
    ∀ {site : Site} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
    {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ}
    (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) site (owner y) tensor met (law (owner y)) (body (owner y)) rad y)
    (part : ReachedGaussianPartition rooms),
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (preferred : L → M), (∀ a, (site.atlas.chart a).toPartialEquiv = extChartAt IM (preferred a)) →
    (∀ a, originalCutoffBody site.atlas preferred a ⊆ interior (site.window a)) →
    ∀ (order₀ p₀ : ℕ) (scalar : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (ex : Fin 2 → ℝ)
    (band : ∀ b, ex b = blockExponent stage ∨ ex b = blockExponent stage+2*par.β)
    (step : Fin 2 → Pos)
    (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
    (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
    {degree slots : ℕ}
    (packets : ∀ b : Fin 2, ∀ v : Σ i : ↥part.labels, part.chargedGridIndex rooms i (step b),
      RadialFixedMomentPacket (arity v.1) degree slots)
    (other : Key → M → ℝ) (waves : Key → ℝ)
    {spectral detPrice : Pos},
    OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive →
    (∀ i : ↥part.labels, 16*(33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
      ≤ part.width i.val) →
    (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds rad floor cap) →
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let ds := fun b => (⟨Real.sqrt (site.amplitude^(ex b)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let Route := Σ b : Fin 2, Σ i : ↥part.labels, part.chargedGridIndex rooms i (step b) × Fin slots
    let index := fun b i => (Fintype.equivFin (part.chargedGridIndex rooms i (step b))).symm
    let atoms := fun b i a => part.radialSiteMomentAtoms rooms order₀ i (arity i) (selected i)
      (packets b ⟨i,index b i a⟩)
    let prim := fun b i => part.chargedGridPrimary rooms order₀ p₀ scalar par (band b) i (ds b) (step b)
    let bands := fun b : Fin 2 => (⟨originalSiteLatticeWeight (atoms b) (prim b)
      (fun _ => (ds b:ℝ)^2),sampledPrimaryLabel⟩ : Weight)
    let lay := fun b : Fin 2 => Σ p : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i (step b)))),
      Fin 1 × Fin slots
    let ticket := fun k : Route => Fintype.equivFin (lay k.1)
      ⟨⟨k.2.1,Fintype.equivFin (part.chargedGridIndex rooms k.2.1 (step k.1)) k.2.2.1⟩,0,k.2.2.2⟩
    let geometry := fun b => part.chargedGridPhaseData rooms order₀ (step b) (ds b) (atoms b)
    let draw := fun k : Route => (packets k.1 ⟨k.2.1,k.2.2.1⟩).rule.node k.2.2.2
    let center := fun k : Route => physicalLatticeSite (step k.1:ℝ) k.2.2.1.2.val
    let ratio := fun k : Route => (rooms k.2.1.val).packet.fieldRatio k.2.2.1.1 (center k) ∘
      (rooms k.2.1.val).packet.key k.2.2.1.1 ∘ radialMomentCommonRead (rooms k.2.1.val).packet.sheet
        (rooms k.2.1.val).packet.arity (arity k.2.1) (selected k.2.1)
    let first := registered_band_weight bands
    let Keys := Σ b : Fin 2, Fin (bands b).weight.count
    let decode : Fin first.weight.count ≃ Keys := (Fintype.equivFin Keys).symm
    let picked := fun a : Fin first.weight.count => geometry (decode a).1 (decode a).2
    let room := fun a : Fin first.weight.count => ((Fintype.equivFin (lay (decode a).1)).symm (decode a).2).1.1
    (∀ a, first.weight.wavelength a = waves (Sum.inl a.val) ∧
      waves (Sum.inl a.val) = site.amplitude^(ex (decode a).1)) →
    ∀ (number : Route ≃ Fin first.weight.count), (∀ k, decode (number k) = ⟨k.1,ticket k⟩) →
    ∀ (letters : Fin first.weight.count → FixedGaussianMaterial site),
    let actual := site.withMaterialPhases (chargedPhaseRegister letters other) waves
    ∀ (cover : MixedPrimaryCover actual first), part.ChargedBufferedLayout rooms cover letters picked room →
    ∀ (rate : ForcingSeedRate),
    let τ := par.β+par.η
    (∀ jj : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage+2*par.β) →
      ∀ o : L, ∀ z ∈ site.obs o,
      let width : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      actual.observedVelocityWindow first o (quarticFeedbackSourceOrder grade depth jj) width rate τ 0 z) →
    ∀ (origins : L → X) {Cut : Type*} [Fintype Cut]
      (grid : RegisteredGridSpectrum actual first first first 0 Cut) (idx : Cut → Fin n → ℤ),
    (∀ c, grid.body c = physicalGridSourceBody site.atlas site.center site.scale origins mesh
      (grid.origin c) (idx c)) →
    (∀ c, (grid.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origins mesh
      (grid.origin c) (idx c)) →
    (∀ (route : Route) (cell₀ : Cut),
      (∃ a, mixedGridCell grid.labels a = cell₀ ∧
        (mixedGridLabel grid.labels a = Finsupp.single (Sum.inl (number route).val) (2:ℤ) ∨
         mixedGridLabel grid.labels a = -Finsupp.single (Sum.inl (number route).val) (2:ℤ))) →
      let gridChart := grid.origin cell₀
      let idx := idx cell₀
      let e := site.chart gridChart
      let base := nativeGridCenter (origins gridChart) mesh idx
      let size₀ := materialGridRadius n mesh
      let physicalMask := physicalGridMask site.atlas site.center site.scale origins mesh gridChart idx
      let slot := number route
      let i := route.2.1
      let j := route.2.2.1.1
      let o := owner i.val
      let d := ds route.1
      let c := center route
      let N₁ := (rooms i.val).normal
      let P := (rooms i.val).packet
      let t := P.key j (radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw route))
      let hc : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2
        ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step route.1) _).mp route.2.2.1.2.property)).1
      let ε := site.amplitude^par.η
      let F₁ := site.reference
      let σ₁ := site.σ
      let φ := actual.phase o
      let wave := actual.wavelength o
      let l : Key := .inl slot.val
      let ka := first.carriers φ wave
      let chart := site.chart o
      let source := chart.target.indicator (physicalMask ∘ (chart.symm : X → M))
      let cell := tsupport physicalMask ∩ tsupport (part.amplitude rooms i)
      let label := Finsupp.single l (2:ℤ)
      cell.Nonempty → ∃ anchor ∈ cell, draw route ∉ spectralFailure (ratio route) ε ∧
      ∃ (Z : Set X) (ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ) (ord : ℕ),
      P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis ∧
      let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
      let center₀ := chart anchor
      let radius := 2*(cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ)))
      let ball₀ := ball center₀ radius
      let Ω := P.window ∩ chart.target
      let field := P.original j
      let addr := (c,field.offset c + P.samplingRadius • t.val)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
      let carrier := materialIntegerPhase label φ wave
      let G := F₁ ∘ (chart.symm : X → M)
      let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
      let physical := field.angular.physical addr (field.inside c hc t)
      let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
        ξ β (field.angular.left addr)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
      Module.finrank ℝ sym.ker = 2 ∧
      PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ ∧
      ball₀ ⊆ Z ∧ J₀ ≤ ord ∧ 0 < ℓ ∧ 0 < cG) →
    ∃ θ : Cut → M → ℝ, (∀ c, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (θ c)) ∧
      (∀ c, ∀ p ∈ tsupport (grid.partition c), θ c =ᶠ[𝓝 p] fun _ => 1) ∧
    let timing := fun t => (ds (number.symm t).1:ℝ)^2
    let witness := fun (cell₀ : Cut) (t₀ : Fin first.weight.count)
        (raw : QuarticComponentData n L grid.count) (placed : QuarticModeField n M) =>
      let route := number.symm t₀
      let gridChart := grid.origin cell₀
      let idx := idx cell₀
      let θ := θ cell₀
      let e := site.chart gridChart
      let base := nativeGridCenter (origins gridChart) mesh idx
      let size₀ := materialGridRadius n mesh
      let physicalMask := physicalGridMask site.atlas site.center site.scale origins mesh gridChart idx
      let slot := number route
      let i := route.2.1
      let j := route.2.2.1.1
      let o := owner i.val
      let d := ds route.1
      let c := center route
      let N₁ := (rooms i.val).normal
      let P := (rooms i.val).packet
      let t := P.key j (radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw route))
      let hc : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2
        ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step route.1) _).mp route.2.2.1.2.property)).1
      let ε := site.amplitude^par.η
      let F₁ := site.reference
      let σ₁ := site.σ
      let φ := actual.phase o
      let wave := actual.wavelength o
      let l : Key := .inl slot.val
      let ka := first.carriers φ wave
      let chart := site.chart o
      let source := chart.target.indicator (physicalMask ∘ (chart.symm : X → M))
      let χ := chart.target.indicator (θ ∘ (chart.symm : X → M))
      let cell := tsupport physicalMask ∩ tsupport (part.amplitude rooms i)
      let label := Finsupp.single l (2:ℤ)
      let rows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart label 0 source
      ∃ anchor ∈ cell, draw route ∉ spectralFailure (ratio route) ε ∧
      ∃ (Z : Set X) (ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ) (ord : ℕ),
      P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis ∧
      let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
      let center₀ := chart anchor
      let radius := 2*(cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ)))
      let ball₀ := ball center₀ radius
      let Ω := P.window ∩ chart.target
      let field := P.original j
      let addr := (c,field.offset c + P.samplingRadius • t.val)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
      let carrier := materialIntegerPhase label φ wave
      let G := F₁ ∘ (chart.symm : X → M)
      let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
      let physical := field.angular.physical addr (field.inside c hc t)
      let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
        ξ β (field.angular.left addr)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
      Module.finrank ℝ sym.ker = 2 ∧
      PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ ∧
      ball₀ ⊆ Z ∧ J₀ ≤ ord ∧ 0 < ℓ ∧ 0 < cG ∧
      tsupport source ⊆ ball₀ ∧ tsupport χ ⊆ ball₀ ∧
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ => 1) ∧
      ForcingJet J₀ mesh univ univ source K ∧ ForcingJet J₀ mesh univ univ χ K ∧
      ∃ (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
        (U V : M → Y) (input : Fin 2 → SchwartzMap X ℂ)
        (T : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ X)
        (r s : SchwartzMap X (StrongDual ℝ (N₁.row c).ker)),
        ((∀ i y, let x := c+(d:ℝ) • y
            let v := metricKernelProjection (N₁.metric x) (N₁.row x) (field.angular.left addr i)
            input i y = ((rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ))/2) ∧
          ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
            fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
              ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) ∧
        ((∀ v : StrongDual ℝ (N₁.row c).ker, (∀ i, v (tests i) = 0) ↔ sym (T v) = v) ∧
          (∀ y (q : (N₁.row c).ker), let x := c+(d:ℝ) • y
            let v := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
            r y q = (rows.1 x v)/2 ∧ s y q = (rows.2 x v)/2) ∧
          let H := P.ordinaryKernelAction j c t 2 A B
          let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
          let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
          a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T (s-SchwartzMap.postcompCLM im H) ∧
          b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T (r-SchwartzMap.postcompCLM re H) ∧
          T = mixedStressRangeSection N₁.stress (N₁.row c) ξ ∧
          let er := r-SchwartzMap.postcompCLM re H
          let ei := s-SchwartzMap.postcompCLM im H
          let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
            (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
          (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
          ∀ k l : ℕ,
            SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
            SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er) ∧
        ∃ sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U, ContMDiff IM 𝓘(ℝ,Y) ∞ V ∧
        tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
        RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω χ
          (ordinaryReturnCovectors c d β carrier A B a b) carrier rows.1 rows.2 U V ∧
        let mode := registeredHarmonicMode U V sU
        let combine := fun (p q : StrongDual ℝ S) =>
          Complex.ofRealCLM.comp p + Complex.I • (Complex.ofRealCLM.comp q)
        let forcing := fun z => combine (rows.1 z) (rows.2 z)
        let cov := ordinaryReturnCovectors c d β carrier A B a b
        let hom := fun z => combine (homogeneousStress N₁.stress G (fun y => χ y • (cov y).1) z)
          (homogeneousStress N₁.stress G (fun y => χ y • (cov y).2) z)
        let src := fun u w z => forcing z (N₁.stress.symm (symmetricSquareProduct X u w))
        let principal := fun z u w => (carrier z * src u w z).re
        RegisteredCutoffMode e base size₀ mode ∧
        RegisteredCutoffMode e base size₀ mode.registered_neg_imag ∧
        let I := Fin (Module.finrank ℝ (N₁.row c).ker)
        let basis := Module.finBasis ℝ (N₁.row c).ker
        let Bmax := ‖Coefficients.ReachedShape.assembleShapeRows h N₁.stress‖ *
          (|F₀| * |E₀| * (|σ₁⁻¹| * (|G₀| / ℓ)))
        let v : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
        let x := fun y : X => c+(d:ℝ) • y
        let O := x ⁻¹' ball₀
        let p := (max 1 ((v:ℝ)/ℓ))^(m+4)
        ∃ K₁ F α γ : ℝ, 0 ≤ K₁ ∧ 0 ≤ F ∧ 0 ≤ α ∧ 0 ≤ γ ∧
        RegisteredSlotTariff h N₁.stress (N₁.metric c) (m+3) cG (p*|G₀|) Bmax
          (p*|R₀*Δ| / ℓ) |R_B| (p*|F₀|) (p*|E₀|) α γ ∧
        let z := center₀
        let unitFee := (registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ (m+3):ℝ) *
          rate.value site.amplitude site.δ τ 0
        let Q := (2*(2:ℝ)^(m+3))*unitFee*unitFee
        let mask := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+3)*K
        let rowFee := (2:ℝ)^(m+3)*mask*(‖integerFeedbackStressRead N₁.stress‖*(Q+Q))
        let freq := (max 1 ‖(2:ℝ) • ξ‖)^(m+4)
        let W₀ := ‖Complex.ofRealCLM‖*freq + (2:ℝ)^(m+4)*freq*‖Complex.I‖
        let cutFee := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+4)*K
        let L₀ := registeredSlotProfileFee (m+4) d β A B a b cutFee W₀
        let H₀ := registeredSlotStressFee N₁.stress (m+3) v cG (p*|G₀|) L₀
        let rotated := (2:ℝ)^(m+3)*((‖Complex.reCLM‖+‖Complex.imCLM‖)*W₀)*rowFee
        let speed := α*(|σ₁| * L₀) + γ*(H₀ + |(1/2:ℝ)| * rotated)
        let atProfile := (max 1 ((d:ℝ)/(v:ℝ)))^(m+3)*speed
        let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
        let clock := registeredProjectionScale m (R₀*Δ)*ℓ
        let w := max (d:ℝ) clock
        let C := (max 1 (w/clock))^(m+1)*F
        let shift := max ((radius+dist center₀ z)/w) ((d:ℝ)/w)*C + ‖proj z-proj c‖
        let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.2.trans_le (le_max_left _ _)⟩
        let gateFee := (max 1 ((gate:ℝ)/(mesh:ℝ)))^(m+1)*K
        let H := P.ordinaryKernelAction j c t 2 A B
        let er := r-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM) H
        let ei := s-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM) H
        let invFee := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
          (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
        let u := 1+ordinaryPrimitiveGramPrice 2 W
        let v₁ := (1+ordinaryPhysicalRowPrice 2 W)^2
        let out := Finset.Iic (m+2,m+1)
        let req := out.biUnion fun i => ids i.1 i.2
        let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
        let price := (2:ℝ)^(m+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v₁
        let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i ei) +
          ∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i er)
        let row := (max 1 ((d:ℝ)/ℓ))^(m+1)*|G₀|
        let fixedFee := fun i : I =>
          let ev := ContinuousLinearMap.apply ℝ S (basis i).val
          registeredKernelFee N₁.stress ξ β m d ⟨1,zero_lt_one⟩ gate K₁ gateFee
            (‖ev‖*C) (‖ev‖*shift) cG row sectionFee price gap size
        let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
        let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
        let R := ‖re‖*rowFee+‖im‖*rowFee
        let stressFee := ‖re‖*H₀+‖im‖*H₀
        let p₀ := proj c
        let back := p₀.codRestrict (N₁.row c).ker
          (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain hc))
            (N₁.row c) (N₁.onto c (P.inDomain hc)))
        let read := fun i => Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
        let cost := ∑ i, (2:ℝ)^m * (‖read i‖ * (‖back‖ * C)) * fixedFee i
        let drift := ((2:ℝ)^m*shift)^2 * ((2:ℝ)^m*C)
        let total := ‖Complex.reCLM‖ * doubleReturnResidualFee m W₀ cost R stressFee drift *
          ‖normalMeanStressReader N₁.stress‖
        ForcingJet (m+3) v ball₀ ball₀ (U ∘ (chart.symm : X → M)) speed ∧
        ForcingJet (m+3) v ball₀ ball₀ (V ∘ (chart.symm : X → M)) speed ∧
        ForcingJet (m+3) d ball₀ ball₀ (U ∘ (chart.symm : X → M)) atProfile ∧
        ForcingJet (m+3) d ball₀ ball₀ (V ∘ (chart.symm : X → M)) atProfile ∧
        0 ≤ total ∧ ∃ err : X → ChartForm X, ContDiffOn ℝ ∞ err ball₀ ∧
          (∀ z ∈ ball₀, ∀ u w, quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ U) z -
            principal z u w = err z u w) ∧
          (∀ k ≤ m, ∀ u w : X, ForcingJet k v ball₀ ball₀ (fun z => err z u w) (total * ‖u‖ * ‖w‖)) ∧
          let speedWidth := v
          let room := tsupport physicalMask ∪ (tsupport U ∪ tsupport V)
          let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside m
          let price := fun p : ℝ => packetTransitionPrice T (m+2) *
            ((max 1 (site.δ/(speedWidth:ℝ)))^(m+2) * (p/(speedWidth:ℝ)))
          let observed := (max 1 ((speedWidth:ℝ)/(v:ℝ)))^(m+3)*speed
          let feeAt := fun k => packetTransportPrice T k * (max 1 ((site.δ/(v:ℝ))^k) * total)
          let tag := fun a => mixedGridLabel grid.labels a
          let signedRows := fun a => quarticFoldedSourceRows N₁.stress ka ka ka chart chart (tag a) 0 source
          let same := fun a => (grid.partition (mixedGridCell grid.labels a) : M → ℝ) = physicalMask
          let active := fun a => same a ∧ (tag a = label ∨ tag a = -label)
          let data : QuarticComponentData n L grid.count :=
            { wavelength := fun _ => (d:ℝ)^2
              carrier := fun b a => observedIntegerCarrier chart (site.chart b) ball₀
                (materialIntegerPhase (tag a) φ wave)
              principal := fun b a => observedIntegerPrincipal chart (site.chart b) ball₀
                (integerReturnPrincipal N₁.stress (signedRows a))
              meanValue := 0
              packetValue := fun b y a => if active a ∧ (site.chart b).symm y ∈ room then price observed else 0
              meanError := 0
              packetError := fun b y k a => if active a ∧ (site.chart b).symm y ∈ room then feeAt k else 0 }
          raw = data ∧ placed = mode
    registeredPairTotal grid origins mesh idx m timing witness

theorem exists_registered_quadratic_total_all_orders_uniform
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    let ids := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h)).choose
    RegisteredQuadraticTotalAt (n:=n) (M:=M) (L:=L) (S:=S) (h:=h) floor cap ids := by
  classical
  intro ids
  unfold RegisteredQuadraticTotalAt
  obtain ⟨fee,nn,plans⟩ := exists_registered_cross_chart_pair_all_orders_uniform
    (n:=n) (M:=M) (L:=L) (S:=S) (h:=h) floor cap lower upper
  refine ⟨fee,nn,?_⟩
  intro grade depth m J₀ high site owner tensor met Host law body rad rooms part
  obtain ⟨K,nK,provide⟩ := plans grade depth J₀ high (site:=site) (owner:=owner) (tensor:=tensor) (met:=met)
    (Host:=Host) (law:=law) (body:=body) (rad:=rad) rooms part
  refine ⟨K,nK,?_⟩
  intro preferred charted covering order₀ p₀ scalar stage par ex band
    step arity selected degree slots packets other waves spectral detPrice funded widths early
    mesh ds Route index atoms prim bands lay ticket geometry draw center ratio first Keys decode picked room
    waveData number decodeNumber letters actual cover receipt rate τ velocities
    origins Cut _ grid idx bodies masks inputs
  choose θ smooth flat purchased using fun cell₀ : Cut =>
    provide preferred charted covering order₀ p₀ scalar par ex band
      step arity selected packets other waves funded widths early waveData number decodeNumber letters
      cover receipt rate velocities origins (grid.origin cell₀) (idx cell₀)
  refine ⟨θ,smooth,fun c p hp => flat c p (by rwa [← masks c]),?_⟩
  intro timing witness
  have zero : first.weight.mean = 0 := by
    have hzero (t : Fin 2) : (bands t).weight.mean = 0 := rfl
    change (bands 0).weight.mean + (bands 1).weight.mean = 0
    rw [hzero,hzero,add_zero]
  refine registered_pair_collect grid cover zero (fun _ => rfl) origins mesh idx m timing witness
    bodies masks funded.2.2.2.1 ?_
  intro cell₀ slot₀ used contact
  let route := number.symm slot₀
  let gridChart := grid.origin cell₀
  let idx₀ := idx cell₀
  let θ₀ := θ cell₀
  let e := site.chart gridChart
  let base := nativeGridCenter (origins gridChart) mesh idx₀
  let size₀ := materialGridRadius n mesh
  let physicalMask := physicalGridMask site.atlas site.center site.scale origins mesh gridChart idx₀
  let slot := number route
  let i := route.2.1
  let j := route.2.2.1.1
  let o := owner i.val
  let d := ds route.1
  let c := center route
  let N₁ := (rooms i.val).normal
  let P := (rooms i.val).packet
  let t := P.key j (radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw route))
  let hc : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2
    ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step route.1) _).mp route.2.2.1.2.property)).1
  let ε := site.amplitude^par.η
  let F₁ := site.reference
  let σ₁ := site.σ
  let φ := actual.phase o
  let wave := actual.wavelength o
  let l : Key := .inl slot.val
  let ka := first.carriers φ wave
  let chart := site.chart o
  let source := chart.target.indicator (physicalMask ∘ (chart.symm : X → M))
  let χ := chart.target.indicator (θ₀ ∘ (chart.symm : X → M))
  let cell := tsupport physicalMask ∩ tsupport (part.amplitude rooms i)
  let label := Finsupp.single l (2:ℤ)
  let rows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart label 0 source
  have slotEq : slot = slot₀ := number.apply_symm_apply slot₀
  have encoded : decode slot = ⟨route.1,ticket route⟩ := decodeNumber route
  have roomEq : room slot = i := by
    change ((Fintype.equivFin (lay (decode slot).1)).symm (decode slot).2).1.1 = i
    rw [encoded]
    simp only [ticket,Equiv.symm_apply_apply,i]
  let mat := letters slot
  have own : cover.source slot = o := by
    rw [← (receipt.1 slot).2.1,(receipt.2 slot).1,roomEq]
  have ownerEq : mat.source = o := (receipt.1 slot).2.1.trans own
  have chartEq : mat.chart = chart := congrArg site.chart ownerEq
  have held : (actual.chart (cover.source slot)).symm '' cover.body slot ⊆
      tsupport (part.amplitude rooms i) := by
    rw [own]
    change chart.symm '' cover.body slot ⊆ _
    rw [← chartEq]
    have hbody := receipt.2 slot
    rw [roomEq] at hbody
    exact hbody.2.2
  rw [slotEq] at held
  have nonempty : cell.Nonempty := by
    obtain ⟨point,hp,hq⟩ := contact
    rw [masks cell₀] at hp
    exact ⟨point,hp,held hq⟩
  have hit : ∃ a, mixedGridCell grid.labels a = cell₀ ∧
      (mixedGridLabel grid.labels a = label ∨ mixedGridLabel grid.labels a = -label) := by
    unfold label l
    rw [slotEq]
    exact used
  obtain ⟨anchor,atCell,tested,Z,ℓ,Δ,cG,G₀,R₀,R_B,F₀,E₀,ord,std,rank,geo,sample,order,pell,hcG⟩ :=
    inputs route cell₀ hit nonempty
  let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
  let center₀ := chart anchor
  let radius := 2*(cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ)))
  let ball₀ := ball center₀ radius
  let Ω := P.window ∩ chart.target
  let field := P.original j
  let addr := (c,field.offset c + P.samplingRadius • t.val)
  let ξ := field.frequency addr
  let β := field.angular.right addr
  let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
  let carrier := materialIntegerPhase label φ wave
  let G := F₁ ∘ (chart.symm : X → M)
  let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
  let physical := field.angular.physical addr (field.inside c hc t)
  let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
  let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
    ξ β (field.angular.left addr)
  let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
  let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
  obtain ⟨contained,gateSupport,flat₀,srcJet,gateJet,A,B,a,b,U,V,input,T,r,s,pay,sectionPay,
    sU,sV,supU,supV,represent,cut,cutNeg,priced⟩ :=
    purchased cell₀ route anchor atCell tested std rank geo sample order pell hcG
  let mode := registeredHarmonicMode U V sU
  let I := Fin (Module.finrank ℝ (N₁.row c).ker)
  let basis := Module.finBasis ℝ (N₁.row c).ker
  let v : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
  let p := (max 1 ((v:ℝ)/ℓ))^(m+4)
  obtain ⟨K₁,F,α,γ,nk,nf,hα,hγ,tariff,unit⟩ := priced basis
  let z := center₀
  have hz : z ∈ ball₀ := by
    have positive : 0 < cmp.choose_spec.2.choose := zero_lt_one.trans_le cmp.choose_spec.2.choose_spec.1
    have hm := mesh.2
    exact mem_ball_self (by unfold radius; positivity)
  obtain ⟨real,imag,realD,imagD,nt,err,reg,defect,testsPaid,both⟩ := unit z hz
  have tiny : (d:ℝ) ≤ 1 := (funded.2.2.2.2.1 (ex route.1) (band route.1)).trans funded.1
  have small : (v:ℝ) ≤ 1 := pow_le_one₀ d.2.le tiny
  let unitFee := (registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ (m+3):ℝ) *
    rate.value site.amplitude site.δ τ 0
  let Q := (2*(2:ℝ)^(m+3))*unitFee*unitFee
  let mask := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+3)*K
  let rowFee := (2:ℝ)^(m+3)*mask*(‖integerFeedbackStressRead N₁.stress‖*(Q+Q))
  let freq := (max 1 ‖(2:ℝ) • ξ‖)^(m+4)
  let W₀ := ‖Complex.ofRealCLM‖*freq + (2:ℝ)^(m+4)*freq*‖Complex.I‖
  let cutFee := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+4)*K
  let L₀ := registeredSlotProfileFee (m+4) d β A B a b cutFee W₀
  let H₀ := registeredSlotStressFee N₁.stress (m+3) v cG (p*|G₀|) L₀
  let rotated := (2:ℝ)^(m+3)*((‖Complex.reCLM‖+‖Complex.imCLM‖)*W₀)*rowFee
  let speed := α*(|σ₁| * L₀) + γ*(H₀ + |(1/2:ℝ)| * rotated)
  let atProfile := (max 1 ((d:ℝ)/(v:ℝ)))^(m+3)*speed
  let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
  let clock := registeredProjectionScale m (R₀*Δ)*ℓ
  let w := max (d:ℝ) clock
  let C := (max 1 (w/clock))^(m+1)*F
  let shift := max ((radius+dist center₀ z)/w) ((d:ℝ)/w)*C + ‖proj z-proj c‖
  let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.2.trans_le (le_max_left _ _)⟩
  let gateFee := (max 1 ((gate:ℝ)/(mesh:ℝ)))^(m+1)*K
  let H := P.ordinaryKernelAction j c t 2 A B
  let er := r-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM) H
  let ei := s-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM) H
  let invFee := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
    (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
  let u := 1+ordinaryPrimitiveGramPrice 2 W
  let v₁ := (1+ordinaryPhysicalRowPrice 2 W)^2
  let out := Finset.Iic (m+2,m+1)
  let req := out.biUnion fun i => ids i.1 i.2
  let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
  let price := (2:ℝ)^(m+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v₁
  let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i ei) +
    ∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i er)
  let row := (max 1 ((d:ℝ)/ℓ))^(m+1)*|G₀|
  let fixedFee := fun i : I =>
    let ev := ContinuousLinearMap.apply ℝ S (basis i).val
    registeredKernelFee N₁.stress ξ β m d ⟨1,zero_lt_one⟩ gate K₁ gateFee
      (‖ev‖*C) (‖ev‖*shift) cG row sectionFee price gap size
  let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
  let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
  let R := ‖re‖*rowFee+‖im‖*rowFee
  let stressFee := ‖re‖*H₀+‖im‖*H₀
  let p₀ := proj c
  let back := p₀.codRestrict (N₁.row c).ker
    (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain hc))
      (N₁.row c) (N₁.onto c (P.inDomain hc)))
  let read := fun i => Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
  let cost := ∑ i, (2:ℝ)^m * (‖read i‖ * (‖back‖ * C)) * fixedFee i
  let drift := ((2:ℝ)^m*shift)^2 * ((2:ℝ)^m*C)
  let total := ‖Complex.reCLM‖ * doubleReturnResidualFee m W₀ cost R stressFee drift *
    ‖normalMeanStressReader N₁.stress‖
  let speedWidth := v
  let room := tsupport physicalMask ∪ (tsupport U ∪ tsupport V)
  let transition := site.atlas.integerPacketTransitionCost site.window site.closed site.inside m
  let price := fun p : ℝ => packetTransitionPrice transition (m+2) *
    ((max 1 (site.δ/(speedWidth:ℝ)))^(m+2) * (p/(speedWidth:ℝ)))
  let observed := (max 1 ((speedWidth:ℝ)/(v:ℝ)))^(m+3)*speed
  let feeAt := fun k => packetTransportPrice transition k * (max 1 ((site.δ/(v:ℝ))^k) * total)
  let tag := fun a => mixedGridLabel grid.labels a
  let signedRows := fun a => quarticFoldedSourceRows N₁.stress ka ka ka chart chart (tag a) 0 source
  let same := fun a => (grid.partition (mixedGridCell grid.labels a) : M → ℝ) = physicalMask
  let active := fun a => same a ∧ (tag a = label ∨ tag a = -label)
  let data : QuarticComponentData n L grid.count :=
    { wavelength := fun _ => (d:ℝ)^2
      carrier := fun b a => observedIntegerCarrier chart (site.chart b) ball₀
        (materialIntegerPhase (tag a) φ wave)
      principal := fun b a => observedIntegerPrincipal chart (site.chart b) ball₀
        (integerReturnPrincipal N₁.stress (signedRows a))
      meanValue := 0
      packetValue := fun b y a => if active a ∧ (site.chart b).symm y ∈ room then price observed else 0
      meanError := 0
      packetError := fun b y k a => if active a ∧ (site.chart b).symm y ∈ room then feeAt k else 0 }
  let fields := fun a => if tag a = label then mode else mode.registered_neg_imag
  refine ⟨data,mode,?_,?_⟩
  · refine ⟨anchor,atCell,tested,Z,ℓ,Δ,cG,G₀,R₀,R_B,F₀,E₀,ord,std,rank,geo,sample,order,pell,hcG,?_⟩
    refine ⟨contained,gateSupport,flat₀,srcJet,gateJet,A,B,a,b,U,V,input,T,r,s,pay,sectionPay,
      sU,sV,supU,supV,represent,cut,cutNeg,?_⟩
    exact ⟨K₁,F,α,γ,nk,nf,hα,hγ,tariff,real,imag,realD,imagD,nt,err,reg,defect,testsPaid,rfl,rfl⟩
  intro a₀ matched
  have sameRow : same a₀ := by
    unfold same
    rw [matched.1]
    exact masks cell₀
  have labelEq : label = Finsupp.single (Sum.inl slot₀.val : Key) (2:ℤ) := by
    unfold label l
    rw [slotEq]
  have dir : tag a₀ = label ∨ tag a₀ = -label := by
    rw [labelEq]
    exact matched.2
  obtain ⟨reads,ready,cutA,imPaid,sign⟩ := both v small grid a₀ ⟨sameRow,dir⟩
  have fieldsEq : fields a₀ =
      (if tag a₀ = Finsupp.single (Sum.inl slot₀.val : Key) (2:ℤ) then mode else mode.registered_neg_imag) := by
    unfold fields
    rw [labelEq]
  refine ⟨rfl,?_⟩
  change registeredPairEntry grid origins mesh idx m data a₀
    (if tag a₀ = Finsupp.single (Sum.inl slot₀.val : Key) (2:ℤ) then mode else mode.registered_neg_imag)
  rw [← fieldsEq]
  refine ⟨reads,ready,?_,imPaid,sign,?_⟩
  · rw [matched.1]
    exact cutA
  have incl : tsupport U ∪ tsupport V ⊆
      tsupport (fields a₀).realField ∪ tsupport (fields a₀).imagField := by
    unfold fields
    split
    · exact Subset.rfl
    refine union_subset_union Subset.rfl ?_
    apply closure_mono
    intro x hx
    change -(V x) ≠ 0
    exact neg_ne_zero.mpr hx
  intro b₀ y outside
  change (site.chart b₀).symm y ∉ tsupport (grid.partition (mixedGridCell grid.labels a₀)) ∪
    (tsupport (fields a₀).realField ∪ tsupport (fields a₀).imagField) at outside
  rw [matched.1,masks cell₀] at outside
  have gone : (site.chart b₀).symm y ∉ room :=
    fun h => outside (union_subset_union Subset.rfl incl h)
  simp [data,gone]

#print axioms exists_registered_quadratic_total_all_orders_uniform

theorem exists_registered_quadratic_total_all_orders
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ ids : ℕ → ℕ → Finset (ℕ × ℕ),
      RegisteredQuadraticTotalAt (n:=n) (M:=M) (L:=L) (S:=S) (h:=h) floor cap ids := by
  exact ⟨(exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h)).choose,
    exists_registered_quadratic_total_all_orders_uniform (n:=n) (M:=M) (L:=L) (S:=S) (h:=h) floor cap lower upper⟩

#print axioms exists_registered_quadratic_total_all_orders

theorem exists_registered_quadratic_total (grade depth : ℕ)
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    let m := quarticFeedbackBase grade depth 0
    ∃ ids : ℕ → ℕ → Finset (ℕ × ℕ), ∃ fee : ℕ → ℕ → ℝ,
    (∀ k l, 0 ≤ fee k l) ∧
    ∀ {site : Site} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
    {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ}
    (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) site (owner y) tensor met (law (owner y)) (body (owner y)) rad y)
    (part : ReachedGaussianPartition rooms),
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (preferred : L → M), (∀ a, (site.atlas.chart a).toPartialEquiv = extChartAt IM (preferred a)) →
    (∀ a, originalCutoffBody site.atlas preferred a ⊆ interior (site.window a)) →
    ∀ (order₀ p₀ : ℕ) (scalar : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (ex : Fin 2 → ℝ)
    (band : ∀ b, ex b = blockExponent stage ∨ ex b = blockExponent stage+2*par.β)
    (step : Fin 2 → Pos)
    (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
    (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
    {degree slots : ℕ}
    (packets : ∀ b : Fin 2, ∀ v : Σ i : ↥part.labels, part.chargedGridIndex rooms i (step b),
      RadialFixedMomentPacket (arity v.1) degree slots)
    (other : Key → M → ℝ) (waves : Key → ℝ)
    {spectral detPrice : Pos},
    OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive →
    (∀ i : ↥part.labels, 16*(33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
      ≤ part.width i.val) →
    (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds rad floor cap) →
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let ds := fun b => (⟨Real.sqrt (site.amplitude^(ex b)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let Route := Σ b : Fin 2, Σ i : ↥part.labels, part.chargedGridIndex rooms i (step b) × Fin slots
    let index := fun b i => (Fintype.equivFin (part.chargedGridIndex rooms i (step b))).symm
    let atoms := fun b i a => part.radialSiteMomentAtoms rooms order₀ i (arity i) (selected i)
      (packets b ⟨i,index b i a⟩)
    let prim := fun b i => part.chargedGridPrimary rooms order₀ p₀ scalar par (band b) i (ds b) (step b)
    let bands := fun b : Fin 2 => (⟨originalSiteLatticeWeight (atoms b) (prim b)
      (fun _ => (ds b:ℝ)^2),sampledPrimaryLabel⟩ : Weight)
    let lay := fun b : Fin 2 => Σ p : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i (step b)))),
      Fin 1 × Fin slots
    let ticket := fun k : Route => Fintype.equivFin (lay k.1)
      ⟨⟨k.2.1,Fintype.equivFin (part.chargedGridIndex rooms k.2.1 (step k.1)) k.2.2.1⟩,0,k.2.2.2⟩
    let geometry := fun b => part.chargedGridPhaseData rooms order₀ (step b) (ds b) (atoms b)
    let draw := fun k : Route => (packets k.1 ⟨k.2.1,k.2.2.1⟩).rule.node k.2.2.2
    let center := fun k : Route => physicalLatticeSite (step k.1:ℝ) k.2.2.1.2.val
    let ratio := fun k : Route => (rooms k.2.1.val).packet.fieldRatio k.2.2.1.1 (center k) ∘
      (rooms k.2.1.val).packet.key k.2.2.1.1 ∘ radialMomentCommonRead (rooms k.2.1.val).packet.sheet
        (rooms k.2.1.val).packet.arity (arity k.2.1) (selected k.2.1)
    let first := registered_band_weight bands
    let Keys := Σ b : Fin 2, Fin (bands b).weight.count
    let decode : Fin first.weight.count ≃ Keys := (Fintype.equivFin Keys).symm
    let picked := fun a : Fin first.weight.count => geometry (decode a).1 (decode a).2
    let room := fun a : Fin first.weight.count => ((Fintype.equivFin (lay (decode a).1)).symm (decode a).2).1.1
    (∀ a, first.weight.wavelength a = waves (Sum.inl a.val) ∧
      waves (Sum.inl a.val) = site.amplitude^(ex (decode a).1)) →
    ∀ (number : Route ≃ Fin first.weight.count), (∀ k, decode (number k) = ⟨k.1,ticket k⟩) →
    ∀ (letters : Fin first.weight.count → FixedGaussianMaterial site),
    let actual := site.withMaterialPhases (chargedPhaseRegister letters other) waves
    ∀ (cover : MixedPrimaryCover actual first), part.ChargedBufferedLayout rooms cover letters picked room →
    ∀ (rate : ForcingSeedRate),
    let τ := par.β+par.η
    (∀ jj : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage+2*par.β) →
      ∀ o : L, ∀ z ∈ site.obs o,
      let width : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      actual.observedVelocityWindow first o (quarticFeedbackSourceOrder grade depth jj) width rate τ 0 z) →
    ∀ (origins : L → X) {Cut : Type*} [Fintype Cut]
      (grid : RegisteredGridSpectrum actual first first first 0 Cut) (idx : Cut → Fin n → ℤ),
    (∀ c, grid.body c = physicalGridSourceBody site.atlas site.center site.scale origins mesh
      (grid.origin c) (idx c)) →
    (∀ c, (grid.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origins mesh
      (grid.origin c) (idx c)) →
    (∀ (route : Route) (cell₀ : Cut),
      (∃ a, mixedGridCell grid.labels a = cell₀ ∧
        (mixedGridLabel grid.labels a = Finsupp.single (Sum.inl (number route).val) (2:ℤ) ∨
         mixedGridLabel grid.labels a = -Finsupp.single (Sum.inl (number route).val) (2:ℤ))) →
      let gridChart := grid.origin cell₀
      let idx := idx cell₀
      let e := site.chart gridChart
      let base := nativeGridCenter (origins gridChart) mesh idx
      let size₀ := materialGridRadius n mesh
      let physicalMask := physicalGridMask site.atlas site.center site.scale origins mesh gridChart idx
      let slot := number route
      let i := route.2.1
      let j := route.2.2.1.1
      let o := owner i.val
      let d := ds route.1
      let c := center route
      let N₁ := (rooms i.val).normal
      let P := (rooms i.val).packet
      let t := P.key j (radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw route))
      let hc : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2
        ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step route.1) _).mp route.2.2.1.2.property)).1
      let ε := site.amplitude^par.η
      let F₁ := site.reference
      let σ₁ := site.σ
      let φ := actual.phase o
      let wave := actual.wavelength o
      let l : Key := .inl slot.val
      let ka := first.carriers φ wave
      let chart := site.chart o
      let source := chart.target.indicator (physicalMask ∘ (chart.symm : X → M))
      let cell := tsupport physicalMask ∩ tsupport (part.amplitude rooms i)
      let label := Finsupp.single l (2:ℤ)
      cell.Nonempty → ∃ anchor ∈ cell, draw route ∉ spectralFailure (ratio route) ε ∧
      ∃ (Z : Set X) (ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ) (ord : ℕ),
      P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis ∧
      let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
      let center₀ := chart anchor
      let radius := 2*(cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ)))
      let ball₀ := ball center₀ radius
      let Ω := P.window ∩ chart.target
      let field := P.original j
      let addr := (c,field.offset c + P.samplingRadius • t.val)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
      let carrier := materialIntegerPhase label φ wave
      let G := F₁ ∘ (chart.symm : X → M)
      let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
      let physical := field.angular.physical addr (field.inside c hc t)
      let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
        ξ β (field.angular.left addr)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
      Module.finrank ℝ sym.ker = 2 ∧
      PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ ∧
      ball₀ ⊆ Z ∧ m+4 ≤ ord ∧ 0 < ℓ ∧ 0 < cG) →
    ∃ θ : Cut → M → ℝ, (∀ c, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (θ c)) ∧
      (∀ c, ∀ p ∈ tsupport (grid.partition c), θ c =ᶠ[𝓝 p] fun _ => 1) ∧
    let timing := fun t => (ds (number.symm t).1:ℝ)^2
    let witness := fun (cell₀ : Cut) (t₀ : Fin first.weight.count)
        (raw : QuarticComponentData n L grid.count) (placed : QuarticModeField n M) =>
      let route := number.symm t₀
      let gridChart := grid.origin cell₀
      let idx := idx cell₀
      let θ := θ cell₀
      let e := site.chart gridChart
      let base := nativeGridCenter (origins gridChart) mesh idx
      let size₀ := materialGridRadius n mesh
      let physicalMask := physicalGridMask site.atlas site.center site.scale origins mesh gridChart idx
      let slot := number route
      let i := route.2.1
      let j := route.2.2.1.1
      let o := owner i.val
      let d := ds route.1
      let c := center route
      let N₁ := (rooms i.val).normal
      let P := (rooms i.val).packet
      let t := P.key j (radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw route))
      let hc : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2
        ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step route.1) _).mp route.2.2.1.2.property)).1
      let ε := site.amplitude^par.η
      let F₁ := site.reference
      let σ₁ := site.σ
      let φ := actual.phase o
      let wave := actual.wavelength o
      let l : Key := .inl slot.val
      let ka := first.carriers φ wave
      let chart := site.chart o
      let source := chart.target.indicator (physicalMask ∘ (chart.symm : X → M))
      let χ := chart.target.indicator (θ ∘ (chart.symm : X → M))
      let cell := tsupport physicalMask ∩ tsupport (part.amplitude rooms i)
      let label := Finsupp.single l (2:ℤ)
      let rows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart label 0 source
      ∃ anchor ∈ cell, draw route ∉ spectralFailure (ratio route) ε ∧
      ∃ (Z : Set X) (ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ) (ord : ℕ),
      P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis ∧
      let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
      let center₀ := chart anchor
      let radius := 2*(cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ)))
      let ball₀ := ball center₀ radius
      let Ω := P.window ∩ chart.target
      let field := P.original j
      let addr := (c,field.offset c + P.samplingRadius • t.val)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
      let carrier := materialIntegerPhase label φ wave
      let G := F₁ ∘ (chart.symm : X → M)
      let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
      let physical := field.angular.physical addr (field.inside c hc t)
      let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
        ξ β (field.angular.left addr)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
      Module.finrank ℝ sym.ker = 2 ∧
      PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ ∧
      ball₀ ⊆ Z ∧ m+4 ≤ ord ∧ 0 < ℓ ∧ 0 < cG ∧
      tsupport source ⊆ ball₀ ∧ tsupport χ ⊆ ball₀ ∧
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ => 1) ∧
      ForcingJet (m+4) mesh univ univ source K ∧ ForcingJet (m+4) mesh univ univ χ K ∧
      ∃ (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
        (U V : M → Y) (input : Fin 2 → SchwartzMap X ℂ)
        (T : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ X)
        (r s : SchwartzMap X (StrongDual ℝ (N₁.row c).ker)),
        ((∀ i y, let x := c+(d:ℝ) • y
            let v := metricKernelProjection (N₁.metric x) (N₁.row x) (field.angular.left addr i)
            input i y = ((rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ))/2) ∧
          ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
            fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
              ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) ∧
        ((∀ v : StrongDual ℝ (N₁.row c).ker, (∀ i, v (tests i) = 0) ↔ sym (T v) = v) ∧
          (∀ y (q : (N₁.row c).ker), let x := c+(d:ℝ) • y
            let v := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
            r y q = (rows.1 x v)/2 ∧ s y q = (rows.2 x v)/2) ∧
          let H := P.ordinaryKernelAction j c t 2 A B
          let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
          let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
          a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T (s-SchwartzMap.postcompCLM im H) ∧
          b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T (r-SchwartzMap.postcompCLM re H) ∧
          T = mixedStressRangeSection N₁.stress (N₁.row c) ξ ∧
          let er := r-SchwartzMap.postcompCLM re H
          let ei := s-SchwartzMap.postcompCLM im H
          let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
            (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
          (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
          ∀ k l : ℕ,
            SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
            SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er) ∧
        ∃ sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U, ContMDiff IM 𝓘(ℝ,Y) ∞ V ∧
        tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
        RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω χ
          (ordinaryReturnCovectors c d β carrier A B a b) carrier rows.1 rows.2 U V ∧
        let mode := registeredHarmonicMode U V sU
        let combine := fun (p q : StrongDual ℝ S) =>
          Complex.ofRealCLM.comp p + Complex.I • (Complex.ofRealCLM.comp q)
        let forcing := fun z => combine (rows.1 z) (rows.2 z)
        let cov := ordinaryReturnCovectors c d β carrier A B a b
        let hom := fun z => combine (homogeneousStress N₁.stress G (fun y => χ y • (cov y).1) z)
          (homogeneousStress N₁.stress G (fun y => χ y • (cov y).2) z)
        let src := fun u w z => forcing z (N₁.stress.symm (symmetricSquareProduct X u w))
        let principal := fun z u w => (carrier z * src u w z).re
        RegisteredCutoffMode e base size₀ mode ∧
        RegisteredCutoffMode e base size₀ mode.registered_neg_imag ∧
        let I := Fin (Module.finrank ℝ (N₁.row c).ker)
        let basis := Module.finBasis ℝ (N₁.row c).ker
        let Bmax := ‖Coefficients.ReachedShape.assembleShapeRows h N₁.stress‖ *
          (|F₀| * |E₀| * (|σ₁⁻¹| * (|G₀| / ℓ)))
        let v : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
        let x := fun y : X => c+(d:ℝ) • y
        let O := x ⁻¹' ball₀
        let p := (max 1 ((v:ℝ)/ℓ))^(m+4)
        ∃ K₁ F α γ : ℝ, 0 ≤ K₁ ∧ 0 ≤ F ∧ 0 ≤ α ∧ 0 ≤ γ ∧
        RegisteredSlotTariff h N₁.stress (N₁.metric c) (m+3) cG (p*|G₀|) Bmax
          (p*|R₀*Δ| / ℓ) |R_B| (p*|F₀|) (p*|E₀|) α γ ∧
        let z := center₀
        let unitFee := (registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ (m+3):ℝ) *
          rate.value site.amplitude site.δ τ 0
        let Q := (2*(2:ℝ)^(m+3))*unitFee*unitFee
        let mask := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+3)*K
        let rowFee := (2:ℝ)^(m+3)*mask*(‖integerFeedbackStressRead N₁.stress‖*(Q+Q))
        let freq := (max 1 ‖(2:ℝ) • ξ‖)^(m+4)
        let W₀ := ‖Complex.ofRealCLM‖*freq + (2:ℝ)^(m+4)*freq*‖Complex.I‖
        let cutFee := (max 1 ((v:ℝ)/(mesh:ℝ)))^(m+4)*K
        let L₀ := registeredSlotProfileFee (m+4) d β A B a b cutFee W₀
        let H₀ := registeredSlotStressFee N₁.stress (m+3) v cG (p*|G₀|) L₀
        let rotated := (2:ℝ)^(m+3)*((‖Complex.reCLM‖+‖Complex.imCLM‖)*W₀)*rowFee
        let speed := α*(|σ₁| * L₀) + γ*(H₀ + |(1/2:ℝ)| * rotated)
        let atProfile := (max 1 ((d:ℝ)/(v:ℝ)))^(m+3)*speed
        let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
        let clock := registeredProjectionScale m (R₀*Δ)*ℓ
        let w := max (d:ℝ) clock
        let C := (max 1 (w/clock))^(m+1)*F
        let shift := max ((radius+dist center₀ z)/w) ((d:ℝ)/w)*C + ‖proj z-proj c‖
        let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.2.trans_le (le_max_left _ _)⟩
        let gateFee := (max 1 ((gate:ℝ)/(mesh:ℝ)))^(m+1)*K
        let H := P.ordinaryKernelAction j c t 2 A B
        let er := r-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM) H
        let ei := s-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM) H
        let invFee := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
          (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
        let u := 1+ordinaryPrimitiveGramPrice 2 W
        let v₁ := (1+ordinaryPhysicalRowPrice 2 W)^2
        let out := Finset.Iic (m+2,m+1)
        let req := out.biUnion fun i => ids i.1 i.2
        let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
        let price := (2:ℝ)^(m+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v₁
        let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i ei) +
          ∑ i ∈ Finset.range (m+2), SchwartzMap.seminorm ℝ 0 i er)
        let row := (max 1 ((d:ℝ)/ℓ))^(m+1)*|G₀|
        let fixedFee := fun i : I =>
          let ev := ContinuousLinearMap.apply ℝ S (basis i).val
          registeredKernelFee N₁.stress ξ β m d ⟨1,zero_lt_one⟩ gate K₁ gateFee
            (‖ev‖*C) (‖ev‖*shift) cG row sectionFee price gap size
        let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
        let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
        let R := ‖re‖*rowFee+‖im‖*rowFee
        let stressFee := ‖re‖*H₀+‖im‖*H₀
        let p₀ := proj c
        let back := p₀.codRestrict (N₁.row c).ker
          (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain hc))
            (N₁.row c) (N₁.onto c (P.inDomain hc)))
        let read := fun i => Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
        let cost := ∑ i, (2:ℝ)^m * (‖read i‖ * (‖back‖ * C)) * fixedFee i
        let drift := ((2:ℝ)^m*shift)^2 * ((2:ℝ)^m*C)
        let total := ‖Complex.reCLM‖ * doubleReturnResidualFee m W₀ cost R stressFee drift *
          ‖normalMeanStressReader N₁.stress‖
        ForcingJet (m+3) v ball₀ ball₀ (U ∘ (chart.symm : X → M)) speed ∧
        ForcingJet (m+3) v ball₀ ball₀ (V ∘ (chart.symm : X → M)) speed ∧
        ForcingJet (m+3) d ball₀ ball₀ (U ∘ (chart.symm : X → M)) atProfile ∧
        ForcingJet (m+3) d ball₀ ball₀ (V ∘ (chart.symm : X → M)) atProfile ∧
        0 ≤ total ∧ ∃ err : X → ChartForm X, ContDiffOn ℝ ∞ err ball₀ ∧
          (∀ z ∈ ball₀, ∀ u w, quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ U) z -
            principal z u w = err z u w) ∧
          (∀ k ≤ m, ∀ u w : X, ForcingJet k v ball₀ ball₀ (fun z => err z u w) (total * ‖u‖ * ‖w‖)) ∧
          let speedWidth := v
          let room := tsupport physicalMask ∪ (tsupport U ∪ tsupport V)
          let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside m
          let price := fun p : ℝ => packetTransitionPrice T (m+2) *
            ((max 1 (site.δ/(speedWidth:ℝ)))^(m+2) * (p/(speedWidth:ℝ)))
          let observed := (max 1 ((speedWidth:ℝ)/(v:ℝ)))^(m+3)*speed
          let feeAt := fun k => packetTransportPrice T k * (max 1 ((site.δ/(v:ℝ))^k) * total)
          let tag := fun a => mixedGridLabel grid.labels a
          let signedRows := fun a => quarticFoldedSourceRows N₁.stress ka ka ka chart chart (tag a) 0 source
          let same := fun a => (grid.partition (mixedGridCell grid.labels a) : M → ℝ) = physicalMask
          let active := fun a => same a ∧ (tag a = label ∨ tag a = -label)
          let data : QuarticComponentData n L grid.count :=
            { wavelength := fun _ => (d:ℝ)^2
              carrier := fun b a => observedIntegerCarrier chart (site.chart b) ball₀
                (materialIntegerPhase (tag a) φ wave)
              principal := fun b a => observedIntegerPrincipal chart (site.chart b) ball₀
                (integerReturnPrincipal N₁.stress (signedRows a))
              meanValue := 0
              packetValue := fun b y a => if active a ∧ (site.chart b).symm y ∈ room then price observed else 0
              meanError := 0
              packetError := fun b y k a => if active a ∧ (site.chart b).symm y ∈ room then feeAt k else 0 }
          raw = data ∧ placed = mode
    registeredPairTotal grid origins mesh idx m timing witness := by
  intro m
  obtain ⟨ids,fee,nn,plans⟩ := exists_registered_quadratic_total_all_orders
    (n:=n) (M:=M) (L:=L) (S:=S) (h:=h) floor cap lower upper
  exact ⟨ids,fee,nn,plans grade depth (m+4) le_rfl⟩

#print axioms exists_registered_quadratic_total

end RegisteredJoinedSlot

/-- Form one physical cover and pay for it by the sum of the two
active counts. The actual buffer membership follows the same readout. -/
theorem registered_band_cover [DecidableEq L]
    {site : Site} {owner : M → L} {r : ℝ}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare Model} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {H : L → Type*} {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
    (R : ∀ p : M, OriginalSpatialSiteRoom (h:=h) site (owner p) tensor metric
      (laws (owner p)) (bodies (owner p)) r p) (E₀ : ReachedGaussianPartition R)
    (U : Fin 2 → Weight) (src : ∀ t, Fin (U t).weight.count → FixedGaussianMaterial site)
    (geometry : ∀ t, Fin (U t).weight.count → L × Model × StrongDual ℝ Model)
    (room : ∀ t, Fin (U t).weight.count → ↥E₀.labels)
    (ph : Fin 2 → (ℕ⊕ℕ) → M → ℝ) (wv : Fin 2 → (ℕ⊕ℕ) → ℝ)
    (cover : ∀ t, MixedPrimaryCover (site.withMaterialPhases (ph t) (wv t)) (U t))
    (rate loss : ℝ≥0)
    (paid : ∀ t, (cover t).countRate = rate ∧ (cover t).loss = loss ∧
      E₀.ChargedBufferedLayout R (cover t) (src t) (geometry t) (room t))
    (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ) :
    let W := registered_band_weight U
    let I := Σ t : Fin 2, Fin (U t).weight.count
    let read : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
    let source := fun p : I => (cover p.1).source p.2
    let body := fun p : I => (cover p.1).body p.2
    let joined := fun p : I => src p.1 p.2
    let geom := fun p : I => geometry p.1 p.2
    let rooms := fun p : I => room p.1 p.2
    ∃ P : MixedPrimaryCover (site.withMaterialPhases phase wave) W,
      P.source = source ∘ read ∧ P.body = body ∘ read ∧ P.countRate = 2*rate ∧ P.loss = loss ∧
      E₀.ChargedBufferedLayout R P (joined ∘ read) (geom ∘ read) (rooms ∘ read) := by
  intro W I read source body joined geom rooms
  have count (o : L) (z : Model) (seen : z ∈ site.obs o) :
      ((activeIntegerPacketModes site.chart (source ∘ read) (body ∘ read) o z).card:ℝ) ≤
        ((2*rate:ℝ≥0):ℝ)*site.amplitude^(-(loss:ℝ)) := by
    let row := fun t => activeIntegerPacketModes site.chart (cover t).source (cover t).body o z
    let all := (Finset.univ : Finset (Fin 2)).sigma row
    let active := activeIntegerPacketModes site.chart (source ∘ read) (body ∘ read) o z
    have subset : active ⊆ all.image read.symm := by
      intro l hl
      refine Finset.mem_image.mpr ⟨read l,?_,read.symm_apply_apply l⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp hl).2⟩⟩
    have size : active.card ≤ all.card := (Finset.card_le_card subset).trans Finset.card_image_le
    have bound (t : Fin 2) : ((row t).card:ℝ) ≤ (rate:ℝ)*site.amplitude^(-(loss:ℝ)) := by
      rw [← (paid t).1,← (paid t).2.1]
      exact (cover t).count o z seen
    calc
      _ ≤ (all.card:ℝ) := by exact_mod_cast size
      _ = ∑ t : Fin 2, ((row t).card:ℝ) := by simp only [all,Finset.card_sigma,Nat.cast_sum]
      _ ≤ ∑ _t : Fin 2, (rate:ℝ)*site.amplitude^(-(loss:ℝ)) := Finset.sum_le_sum (fun t _ => bound t)
      _ = _ := by rw [Fin.sum_univ_two]; push_cast; ring
  let P : MixedPrimaryCover (site.withMaterialPhases phase wave) W :=
    ⟨source ∘ read,body ∘ read,fun a => Sum.inl a.val,
      fun a => (cover (read a).1).closed (read a).2,
      fun a => (cover (read a).1).realBody (read a).2,
      fun a => (cover (read a).1).imagBody (read a).2,
      fun _ => Or.inl rfl,2*rate,loss,count⟩
  refine ⟨P,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro l
    exact (paid (read l).1).2.2.1 (read l).2
  · intro l
    exact (paid (read l).1).2.2.2 (read l).2

#print axioms registered_band_cover

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
