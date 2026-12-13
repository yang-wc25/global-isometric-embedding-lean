import CriticalEmbedding.Feedback.SignedColumnScale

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
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section FailedRadialRoom
open Installation.PolarGap
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → Key → X → ℝ) (wave₀ : L → Key → ℝ)
local notation "roomSite" => physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
  g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
section TransitionPrice
section RegisteredCoreCost
open GlobalEmbedding.Upgrade
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
section UniformCore

section SignedTwoHop

open Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms Installation.NativeAccelerationJets
open scoped Classical

private theorem observerUnionCount {I J : Type*} [DecidableEq I]
    (one : Finset I) (via : Finset J) (second : J → Finset I) {A : ℝ}
    (h₁ : (one.card:ℝ) ≤ A) (h₂ : (via.card:ℝ) ≤ A)
    (h₃ : ∀ i, ((second i).card:ℝ) ≤ A) :
    ((one ∪ via.biUnion second).card:ℝ) ≤ A + A*A := by
  have nn := (Nat.cast_nonneg one.card : (0:ℝ) ≤ _).trans h₁
  have h : (one ∪ via.biUnion second).card ≤ one.card + ∑ i ∈ via, (second i).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hc : ((one ∪ via.biUnion second).card:ℝ) ≤
      (one.card:ℝ) + ∑ i ∈ via, ((second i).card:ℝ) := by exact_mod_cast h
  refine hc.trans (add_le_add h₁ ?_)
  calc
    _ ≤ ∑ _i ∈ via, A := Finset.sum_le_sum fun i _ => h₃ i
    _ = via.card * A := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ nn

theorem ReachedGaussianPartition.registered_prior_dead
    (step d : Pos) (β : ℝ) (j : E₀.registeredSheetIndex R step)
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} (Q : OriginalAngularAtoms ν)
    (F : GlobalSamplingPrimary Θ n M) (T : Fin Q.count → FixedGaussianMaterial site)
    (amp : Fin Q.count → ℝ) :
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R j.1 step)).symm j.2
    let c := physicalLatticeSite (step:ℝ) loc.2.val
    (∀ a, (T a).source = owner j.1.val ∧
      (T a).chart.symm '' (T a).body ⊆ tsupport (E₀.amplitude R j.1) ∧
      (∀ y ∈ (T a).body, ∀ k, |(y-c) k| ≤ (d:ℝ)*(3/site.amplitude^β)) ∧
      (Q.positions F).realPosition a = amp a • (T a).onManifold (T a).nativeReal ∧
      (Q.positions F).imagPosition a = amp a • (T a).onManifold (T a).nativeImag) →
    ∀ o : L, ∀ z ∈ (site.chart o).target,
      ¬ E₀.registeredFeedbackLive R step d β ((site.chart o).symm z) j →
      Q.diagonal F (site.chart o) z = 0 := by
  intro loc c fields o z hz dead
  let ob := site.chart o
  apply Finset.sum_eq_zero
  intro a _
  obtain ⟨home,held,tight,fr,fi⟩ := fields a
  have off : ob.symm z ∉ (T a).chart.symm '' (T a).body := by
    intro hit
    apply dead
    refine ⟨held hit,?_⟩
    obtain ⟨y,hy,eq⟩ := hit
    have back : site.chart (owner j.1.val) (ob.symm z) = y := by
      rw [← eq,← home]
      exact (T a).chart.right_inv ((T a).target hy)
    change ∀ k, |(site.chart (owner j.1.val) (ob.symm z)-c) k| ≤ _
    rw [back]
    exact tight y hy
  exact registered_slot_off (T a) (Q.positions F) a (amp a) fr fi ob
    (signedObserverAtlas (site:=site) o) z hz off


set_option maxHeartbeats 9000000 in
/-- The signed terms travel by a sampling point, whereas the Taylor terms
are local. Both legs use the actual registered spacing, possibly at
different widths. A single set controls every derivative and every stage. -/
theorem ReachedGaussianPartition.registered_two_hop
    (order q : ℕ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (count : ℕ) (sheets : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ count)
    (step d step₂ d₂ : Pos)
    (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^par.β)
    (spacing₂ : (step₂:ℝ) = (d₂:ℝ)*site.amplitude^par.β)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (off : ∀ j, (seed j).registeredVanish R E₀ {x | ¬ E₀.registeredFeedbackLive R step d par.β x j})
    (o : L) (z : X) (hz : z ∈ (site.chart o).target)
    (B : E₀.registeredSheetIndex R step₂ → ℝ)
    (prior : X → E₀.registeredSheetIndex R step₂ → ChartForm X)
    (priorOff : ∀ y ∈ (site.chart o).target, ∀ i,
      ¬ E₀.registeredFeedbackLive R step₂ d₂ par.β ((site.chart o).symm y) i → prior y i = 0) :
    let ob := site.chart o
    let I₀ := E₀.registeredSheetIndex R step₂
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step₂)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step₂:ℝ) (loc i).2.val
    let Hⱼ := fun j => (seed j).registeredSignedStage R E₀ order
    let density := fun j m (i : I₀) => (Hⱼ j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let signed := fun j m y => ∑ i : I₀, (density j m i / B i) • prior y i
    let poly := fun j m y => ∑ l ∈ Finset.range (q-m+1), (d₂:ℝ)^l •
      ∑ i : ↥E₀.labels, chartTensorField ob ((Hⱼ j m).contribution R E₀ order 1 l 0 i).val y
    let active := (registeredReturnCount n M L count:ℝ)*(9^n*site.amplitude^(-(blockExponent stage/1024)))
    ∃ keep : Finset (E₀.registeredSheetIndex R step), (keep.card:ℝ) ≤ active + active*active ∧
      ∀ j ∉ keep, ∀ m : Fin (q+1),
        (fun y => signed j m.val y - poly j m.val y) =ᶠ[𝓝 z] (fun _ => (0 : ChartForm X)) := by
  classical
  intro ob I₀ loc c Hⱼ density signed poly active
  let live := E₀.registeredFeedbackLive R step d par.β
  let live₂ := E₀.registeredFeedbackLive R step₂ d₂ par.β
  let first := fun x => Finset.univ.filter (live x)
  let via := Finset.univ.filter (live₂ (ob.symm z))
  let point := fun i : I₀ => (site.chart (owner i.1.val)).symm (c i)
  let second := fun i => first (point i)
  have bound (x) : ((first x).card:ℝ) ≤ active :=
    E₀.registered_feedback_count R par count w bumps sheets step d spacing x
  have cap : (via.card:ℝ) ≤ active :=
    E₀.registered_feedback_count R par count w bumps sheets step₂ d₂ spacing₂ (ob.symm z)
  refine ⟨first (ob.symm z) ∪ via.biUnion second,
    observerUnionCount _ _ _ (bound _) cap (fun i => bound (point i)),?_⟩
  intro j hj m
  let U := {x | ¬ live x j}
  have op : IsOpen U := (E₀.registered_live_closed R step d par.β j).isOpen_compl
  have dead : ob.symm z ∈ U := fun hit =>
    hj (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩)))
  have ct := ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)
  have nearby : ∀ᶠ y in 𝓝 z, ob.symm y ∈ U := ct.preimage_mem_nhds (op.mem_nhds dead)
  have stable : ∀ᶠ y in 𝓝 z, ∀ i, live₂ (ob.symm y) i → live₂ (ob.symm z) i := by
    apply eventually_all.mpr
    intro i
    by_cases h : live₂ (ob.symm z) i
    · exact Eventually.of_forall fun _ _ => h
    have «near» : ∀ᶠ y in 𝓝 z, ¬ live₂ (ob.symm y) i :=
      ct.preimage_mem_nhds ((E₀.registered_live_closed R step₂ d₂ par.β i).isOpen_compl.mem_nhds h)
    exact «near».mono fun _ nothit hit => (nothit hit).elim
  have inactive := (seed j).registered_stage_off R E₀ order U op (off j) m.val
  filter_upwards [nearby,stable,ob.open_target.mem_nhds hz] with y hy st hy'
  have s : signed j m.val y = 0 := by
    unfold signed
    apply Finset.sum_eq_zero
    intro i _
    by_cases hit : live₂ (ob.symm y) i
    · have iv : i ∈ via := Finset.mem_filter.mpr ⟨Finset.mem_univ _,st i hit⟩
      have gone : point i ∈ U := fun h => hj (Finset.mem_union.mpr (.inr
        (Finset.mem_biUnion.mpr ⟨i,iv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)))
      have room : c i ∈ (E₀.equation R i.1).domain :=
        (E₀.buffer i.1.val).2.trans inter_subset_left
          ((mem_physicalLatticeSites (closedBall (R i.1.val).center (E₀.width i.1.val))
            (isCompact_closedBall _ _) step₂ _).mp (loc i).2.property)
      have zero : density j m.val i = 0 :=
        (Hⱼ j m.val).registered_density_off R E₀ order U inactive i.1 (loc i).1 room gone
      rw [zero,zero_div,zero_smul]
    · rw [priorOff y hy' i hit,smul_zero]
  have t : poly j m.val y = 0 := by
    unfold poly
    apply Finset.sum_eq_zero
    intro l _
    have zero : (∑ i : ↥E₀.labels,
        chartTensorField ob ((Hⱼ j m.val).contribution R E₀ order 1 l 0 i).val y) = 0 :=
      Finset.sum_eq_zero fun i _ =>
        (Hⱼ j m.val).registered_contribution_off R E₀ order U op inactive l i o y hy' hy
    rw [zero,smul_zero]
  exact (congrArg₂ (· - ·) s t).trans (sub_zero _)


/-- Only local charges on the retained columns are needed. -/
theorem registered_two_hop_budget {I : Type*} [Fintype I] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (d : Pos) (q k : ℕ)
    (z : X) (err : I → Fin (q+1) → X → V) (A : ℝ)
    (sparse : ∃ keep : Finset I, (keep.card:ℝ) ≤ A + A*A ∧
      ∀ j ∉ keep, ∀ m, err j m =ᶠ[𝓝 z] (fun _ => 0))
    (K : Fin (q+1) → ℝ) (nn : ∀ m, 0 ≤ K m)
    (localCost : ∀ j (m : Fin (q+1)), (d:ℝ)^m.val * ‖iteratedFDeriv ℝ k (err j m) z‖ ≤ K m) :
    ∃ fee : I → Fin (q+1) → ℝ,
      (∀ j (m : Fin (q+1)), (d:ℝ)^m.val * ‖iteratedFDeriv ℝ k (err j m) z‖ ≤ fee j m) ∧
      (∑ j, ∑ m, fee j m) ≤ (A + A*A) * ∑ m, K m := by
  classical
  obtain ⟨keep,card,zero⟩ := sparse
  let fee := fun j : I => fun m => if j ∈ keep then K m else 0
  refine ⟨fee,?_,?_⟩
  · intro j m
    dsimp only [fee]
    split_ifs with h
    · exact localCost j m
    · rw [((zero j h m).iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,
        Pi.zero_apply,norm_zero,mul_zero]
  have reduce : (∑ j, ∑ m, fee j m) = ∑ _j ∈ keep, ∑ m, K m := by
    trans ∑ j ∈ keep, ∑ m, fee j m
    · symm
      apply Finset.sum_subset (Finset.subset_univ keep)
      intro j _ h
      simp [fee,h]
    · exact Finset.sum_congr rfl fun j h => by simp [fee,h]
  rw [reduce,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right card (Finset.sum_nonneg fun m _ => nn m)

#print axioms ReachedGaussianPartition.registered_prior_dead
#print axioms ReachedGaussianPartition.registered_two_hop
#print axioms registered_two_hop_budget

end SignedTwoHop

section JointGaugeMoments

open GlobalEmbedding.Upgrade GlobalEmbedding.Paper.SymmetricSquareNorms
  Installation.NativeAccelerationJets Metric

/-- A fixed chart diagonal reader. No moving inverse, kernel basis or
second selection of angular directions is involved. -/
def registeredGroundDiagonal {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (_N : NormalMeanChart S h F e σ) (z u : X) : Y →L[ℝ] ℝ :=
  let Fc := F ∘ (e.symm : X → M)
  let II := (LinearMap.range (fderiv ℝ Fc z).toLinearMap)ᗮ.starProjection
    (fderiv ℝ (fderiv ℝ Fc) z u u)
  σ⁻¹ • innerSL ℝ II

theorem registered_ground_diagonal {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (N : NormalMeanChart S h F e σ) (z : X) (hz : z ∈ N.domain)
    {ξ b : StrongDual ℝ X} (null : mixedStressPencil N.stress (N.row z) ξ b = 0) (u : X) :
    registeredGroundDiagonal N z u (N.groundVector z ξ b) = ξ u * b u := by
  let q := N.stress.symm (symmetricSquareProduct X u u)
  let coeff := metricRowCoefficient (N.metric z) (N.row z) (mixedStressCovector N.stress ξ b)
  have recovered := N.groundVector_recovered hz ξ b
    ((mem_normedMixedStressPencil_ker_iff _ _ _ _).mpr
      ((mem_mixedStressPencil_ker_iff _ _ _ _).mp null))
  have diag : coeff (N.row z q) = ξ u * b u := by
    refine (DFunLike.congr_fun recovered q).trans ?_
    dsimp only [q]
    rw [mixedStressCovector_apply,N.stress.apply_symm_apply,contractionKernelCovectorEval_apply,
      contractionKernelQuotientMap_product]
    simp only [map_smul,map_add,smul_eq_mul] <;> ring!
  let w := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm coeff
  have read : inner ℝ w (N.row z q) = ξ u * b u := by
    change (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)) w (N.row z q) = ξ u * b u
    rw [show (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)) w = coeff from
      (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).apply_symm_apply coeff]
    exact diag
  dsimp only [q] at read
  rw [N.shape z hz,real_inner_smul_right,(N.frame z).adjoint_inner_right,real_inner_comm] at read
  exact read

private def jointFrequencyMass (ξ : StrongDual ℝ X) : ℝ :=
  ∑ i, (ξ (nativeSlotBasis n i))^2

private theorem jointFrequencyMass_pos {ξ : StrongDual ℝ X} (nz : ξ ≠ 0) :
    0 < jointFrequencyMass ξ := by
  obtain ⟨i,hi⟩ : ∃ i, ξ (nativeSlotBasis n i) ≠ 0 := by
    by_contra! all
    apply nz
    have eq : ξ.toLinearMap = (0 : StrongDual ℝ X).toLinearMap :=
      (nativeSlotBasis n).ext (fun j => all j)
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun eq v
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (f:=fun i => (ξ (nativeSlotBasis n i))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem jointSmoothInverse {K : Set ℝ} (compact : IsCompact K) (nz : 0 ∉ K) :
    ∃ inv : ℝ → ℝ, ContDiff ℝ ∞ inv ∧ ∀ s ∈ K, inv s * s = 1 := by
  obtain ⟨χ,_,sm,_,supp,_,_,inside,one⟩ := Smoothing.exists_buffer_cutoff compact
    (isClosed_singleton : IsClosed ({0} : Set ℝ)).isOpen_compl (fun s hs eq => nz ((show s = 0 from eq) ▸ hs))
  have zero : χ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hit => supp hit rfl
  let den := fun s : ℝ => s^2 + (1-χ s)^2
  have good (s : ℝ) : den s ≠ 0 := by
    by_cases h : s = 0
    · simp [den,h,zero]
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
  have smooth : ContDiff ℝ ∞ den := (contDiff_id.pow 2).add ((contDiff_const.sub sm).pow 2)
  refine ⟨fun s => s / den s,contDiff_id.div smooth good,?_⟩
  intro s hs
  have sn : s ≠ 0 := fun h => nz (h ▸ hs)
  have unit : χ s = 1 := one (inside hs)
  dsimp only [den]
  rw [unit,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
  field_simp [sn] <;> ring


/-- The right covectors are smooth observations of the original Gaussian
parameters on every compact family of nonzero frequencies. The inverse
is regularized only off that family. -/
theorem registered_joint_reader {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (N : NormalMeanChart S h F e σ) (z : X) (hz : z ∈ N.domain)
    (K : Set (StrongDual ℝ X)) (compact : IsCompact K) (nz : 0 ∉ K) :
    ∃ read : StrongDual ℝ X × Y → StrongDual ℝ X, ContDiff ℝ ∞ read ∧
      ∀ ξ ∈ K, ∀ b : StrongDual ℝ X, mixedStressPencil N.stress (N.row z) ξ b = 0 →
        read (ξ,N.groundVector z ξ b) = b := by
  classical
  have smooth : ContDiff ℝ ∞ (jointFrequencyMass (n:=n)) := by
    unfold jointFrequencyMass
    exact ContDiff.sum fun i _ => (contDiff_id.clm_apply contDiff_const).pow 2
  have gone : 0 ∉ jointFrequencyMass '' K := by
    rintro ⟨ξ,hξ,bad⟩
    exact (jointFrequencyMass_pos (show ξ ≠ 0 from fun h => nz (h ▸ hξ))).ne' bad.symm
  obtain ⟨inv,reg,back⟩ := jointSmoothInverse (compact.image smooth.continuous) gone
  let E := nativeSlotBasis n
  let «D» := registeredGroundDiagonal N z
  let val := fun (p : StrongDual ℝ X × Y) (v : X) =>
    inv (jointFrequencyMass p.1) * ∑ i : Fin n,
      (p.1 (E i) * («D» (E i+v) p.2 - «D» (E i) p.2 - «D» v p.2) - p.1 v * «D» (E i) p.2)
  let read := fun p => ∑ j : Fin n, val p (E j) • (E.coord j).toContinuousLinearMap
  refine ⟨read,?_,?_⟩
  · unfold read
    apply ContDiff.sum
    intro j _
    refine ContDiff.smul ?_ contDiff_const
    unfold val
    refine (reg.comp (smooth.comp contDiff_fst)).mul ?_
    apply ContDiff.sum
    intro i _
    exact ((contDiff_fst.clm_apply contDiff_const).mul
      ((((«D» (E i+E j)).contDiff.comp contDiff_snd).sub ((«D» (E i)).contDiff.comp contDiff_snd)).sub
        ((«D» (E j)).contDiff.comp contDiff_snd))).sub
      ((contDiff_fst.clm_apply contDiff_const).mul ((«D» (E i)).contDiff.comp contDiff_snd))
  · intro ξ hξ b null
    let ground := N.groundVector z ξ b
    have value (v : X) : val (ξ,ground) v = b v := by
      have term (i : Fin n) :
          ξ (E i) * («D» (E i+v) ground - «D» (E i) ground - «D» v ground) - ξ v * «D» (E i) ground =
            (ξ (E i))^2 * b v := by
        have eq (u) : «D» u ground = ξ u * b u := registered_ground_diagonal N z hz null u
        rw [eq,eq,eq,map_add,map_add]
        ring
      dsimp only [val]
      simp only [term,← Finset.sum_mul]
      rw [← mul_assoc,show inv (jointFrequencyMass ξ) * ∑ i, (ξ (E i))^2 = 1 from
        back _ ⟨ξ,hξ,rfl⟩,one_mul]
    have eq : (read (ξ,ground)).toLinearMap = b.toLinearMap := by
      apply E.ext
      intro j
      change read (ξ,ground) (E j) = b (E j)
      simp [read,value,Module.Basis.coord_apply]
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun eq v


variable (Rᵣ:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
    (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) r xm)
    (Eᵣ:ReachedGaussianPartition Rᵣ)

set_option maxHeartbeats 9000000 in
/-- Recover both right columns at every actual angle before the nodes are
selected. Nonvanishing comes from the original physical sample. -/
theorem ReachedGaussianPartition.registered_radial_reader
    (i : ↥Eᵣ.labels) (a : Fin (Rᵣ i.val).packet.count)
    (arity : Fin (Rᵣ i.val).packet.count → ℕ)
    (selected : (Rᵣ i.val).packet.arity = fun j => arity j+1)
    (z : X) (hz : z ∈ (Eᵣ.equation Rᵣ i).domain) {J : ℕ} {cost : ℝ}
    (paid : (Rᵣ i.val).packet.FrozenAngularJets J cost) :
    let P := (Rᵣ i.val).packet
    let field := P.original a
    let point := radialMomentCommonRead P.sheet P.arity arity selected
    let pt := fun θ => (z,field.offset z + P.samplingRadius • (point θ).val a)
    ∃ read : StrongDual ℝ X × Y → StrongDual ℝ X, ContDiff ℝ ∞ read ∧
      ∀ θ : radialMomentBody arity, ∀ l : Fin 2,
        read (field.frequency (pt θ),field.angular.realGround l (pt θ)) =
          field.angular.right (pt θ) l := by
  intro P field point pt
  let N := (Rᵣ i.val).normal
  have window : z ∈ P.window := (Rᵣ i.val).subset hz
  have live (θ : radialMomentBody arity) : pt θ ∈ field.angular.guard :=
    P.phasePoint_mem a (point θ) z window
  letI : CompactSpace (radialMomentBody arity) :=
    isCompact_iff_compactSpace.mp (isCompact_univ_pi
      (fun j => nativeRadialBody_compact (nativeSamplingUnitBall_compact (arity j))))
  let angle := fun θ : radialMomentBody arity => P.samplingRadius • (point θ).val a
  have coord (θ : radialMomentBody arity) :
      radialMomentSheetProjection a (congrFun selected a) θ.val = (point θ).val a :=
    (radialMomentSheet_cast a (congrFun selected a) θ.val).trans
      (radialMomentCommonRead_coordinate P.sheet P.arity arity selected θ a).symm
  have ac : Continuous angle := by
    simp only [angle,← coord]
    exact ((radialMomentSheetProjection a (congrFun selected a)).continuous.comp
      continuous_subtype_val).const_smul _
  obtain ⟨U,_,regular,valid⟩ := paid a z window
  have hit (θ : radialMomentBody arity) : angle θ ∈ U :=
    (valid (P.key a (point θ)) _ ⟨P.radius_pos.le,le_rfl⟩).1
  let freq := fun θ => field.frequency (pt θ)
  have fc : Continuous freq :=
    (regular.continuousOn.comp_continuous ac hit).fst
  have nz : 0 ∉ Set.range freq := by
    rintro ⟨θ,eq⟩
    exact (registered_native_polarizations (field.angular.physical (pt θ) (live θ))).1 eq
  obtain ⟨read,sm,eq⟩ := registered_joint_reader N z (P.inDomain window) (Set.range freq)
    (isCompact_range fc) nz
  refine ⟨read,sm,?_⟩
  intro θ l
  exact eq _ (mem_range_self (f:=freq) θ) _ ((field.angular.physical (pt θ) (live θ)).1 l)


local notation "JT" => RadialGaussianTuple n
local notation "JP" => RadialGaussianTuple n × CriticalEmbedding.E n

def registeredJointGaugeResponse (read : StrongDual ℝ X × Y → StrongDual ℝ X)
    (lift : StrongDual ℝ X →L[ℝ] Y) (χ : X → ℝ) (d : Pos) (u v : X) (p : JP) : ℝ :=
  let ξ := p.1.1
  let b := read (ξ,p.1.2.2.2.1)
  let c := read (ξ,p.1.2.2.2.2)
  let L := registeredGaugeSlope ξ b (lift b) (lift ξ)
  let K := registeredGaugeSlope ξ c (lift c) (lift ξ)
  let a₀ := fun y => χ y * Real.exp (-(p.1.2.1 y y)/2) * Real.cos (p.1.2.2.1 y y/2)
  let a₁ := fun y => χ y * Real.exp (-(p.1.2.1 y y)/2) * Real.sin (p.1.2.2.1 y y/2)
  let P := registeredGaugeProfile a₀ a₁ d (lift b) (lift c) L K
  let Q := registeredGaugeProfile a₁ (-a₀) d (lift b) (lift c) L K
  registeredGaugeCorrection P Q ξ d p.2 u v

private theorem jointRowSmooth (P Q : JP → Y) (d : Pos) (u : X)
    (a : ContDiff ℝ ∞ P) (b : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (fun p : JP =>
      registeredGaugeRow (fun y => P (p.1,y)) (fun y => Q (p.1,y)) p.1.1 d p.2 u) := by
  have partialRow : ContDiff ℝ ∞ (Function.uncurry fun (p : JP) (y : X) => P (p.1,y)) :=
    a.comp (by fun_prop)
  have derivative : ContDiff ℝ ∞ (fun p : JP => fderiv ℝ (fun y => P (p.1,y)) p.2 u) :=
    partialRow.fderiv_apply contDiff_snd contDiff_const (by simp)
  exact (derivative.const_smul (d:ℝ)).sub ((contDiff_fst.fst.clm_apply contDiff_const).smul b)

set_option maxHeartbeats 4500000 in
theorem registered_joint_gauge_smooth (read : StrongDual ℝ X × Y → StrongDual ℝ X)
    (sm : ContDiff ℝ ∞ read) (lift : StrongDual ℝ X →L[ℝ] Y) (χ : X → ℝ)
    (sc : ContDiff ℝ ∞ χ) (d : Pos) (u v : X) :
    ContDiff ℝ ∞ (registeredJointGaugeResponse read lift χ d u v) := by
  let ξ := fun p : JP => p.1.1
  let b := fun p : JP => read (ξ p,p.1.2.2.2.1)
  let c := fun p : JP => read (ξ p,p.1.2.2.2.2)
  have sf : ContDiff ℝ ∞ ξ := contDiff_fst.fst
  have sb : ContDiff ℝ ∞ b := sm.comp (sf.prodMk contDiff_fst.snd.snd.snd.fst)
  have sd : ContDiff ℝ ∞ c := sm.comp (sf.prodMk contDiff_fst.snd.snd.snd.snd)
  let slope := fun (f : JP → StrongDual ℝ X) (p : JP) =>
    registeredGaugeSlope (ξ p) (f p) (lift (f p)) (lift (ξ p)) p.2
  have ss (f : JP → StrongDual ℝ X) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (slope f) :=
    (((sf.clm_apply contDiff_snd).smul (lift.contDiff.comp hf)).add
      ((hf.clm_apply contDiff_snd).smul (lift.contDiff.comp sf))).const_smul (1/2:ℝ)
  let amp := fun p : JP => χ p.2 * Real.exp (-(p.1.2.1 p.2 p.2)/2)
  let t := fun p : JP => p.1.2.2.1 p.2 p.2/2
  have sa : ContDiff ℝ ∞ amp := (sc.comp contDiff_snd).mul
    ((((contDiff_fst.snd.fst.clm_apply contDiff_snd).clm_apply contDiff_snd).neg.div_const 2).exp)
  have st : ContDiff ℝ ∞ t :=
    ((contDiff_fst.snd.snd.fst.clm_apply contDiff_snd).clm_apply contDiff_snd).div_const _
  let first := fun p => (d:ℝ) • lift (c p) - slope b p
  let last := fun p => (-(d:ℝ)) • lift (b p) - slope c p
  have left : ContDiff ℝ ∞ first := ((lift.contDiff.comp sd).const_smul _).sub (ss b sb)
  have right : ContDiff ℝ ∞ last := ((lift.contDiff.comp sb).const_smul _).sub (ss c sd)
  let P := fun p => (amp p * Real.cos (t p)) • first p - (amp p * Real.sin (t p)) • last p
  let Q := fun p => (amp p * Real.sin (t p)) • first p - (-(amp p * Real.cos (t p))) • last p
  have sp : ContDiff ℝ ∞ P := ((sa.mul st.cos).smul left).sub ((sa.mul st.sin).smul right)
  have sq : ContDiff ℝ ∞ Q := ((sa.mul st.sin).smul left).sub ((sa.mul st.cos).neg.smul right)
  exact contDiff_const.mul (((jointRowSmooth P Q d u sp sq).inner ℝ
      (jointRowSmooth P Q d v sp sq)).add
    ((jointRowSmooth Q (-P) d u sq sp.neg).inner ℝ (jointRowSmooth Q (-P) d v sq sp.neg)))


open Installation.FirstJetClass in
def registeredJointLift {site : Site} (i : L) (z : X) : StrongDual ℝ X →L[ℝ] Y :=
  let G := site.reference ∘ ((site.chart i).symm : X → M)
  let T := (site.scale:ℝ)⁻¹ • fderiv ℝ G z
  site.slope • (freeGramRightInverse T).comp
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap

set_option maxHeartbeats 13000000 in
/-- The gauge term on the same positive radial rule. The response price
is uniform in the nodes, weights and slot count. The cutoff is frozen at
the chosen center, not differentiated as an angular parameter. -/
theorem ReachedGaussianPartition.registered_joint_atoms
    (order : ℕ) (i : ↥Eᵣ.labels) (a : Fin (Rᵣ i.val).packet.count)
    (arity : Fin (Rᵣ i.val).packet.count → ℕ)
    (selected : (Rᵣ i.val).packet.arity = fun j => arity j+1)
    (z : X) (hz : z ∈ (Eᵣ.equation Rᵣ i).domain)
    (degree m : ℕ) (cost coord : ℝ)
    (paid : (Rᵣ i.val).packet.FrozenAngularJets (degree+1+m) cost)
    (one : 1 ≤ coord)
    (forward : ‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖ ≤ coord)
    (backward : ‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖ ≤ coord)
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (d : Pos) (u v : X) (Z : Set X) (compact : IsCompact Z) :
    let P := (Rᵣ i.val).packet
    let field := P.original a
    let lift := registeredSlowColumn (site:=site) (owner i.val) z
    let correction := fun θ : P.commonBody =>
      let pt := (z,field.offset z + P.samplingRadius • θ.val a)
      let g := P.sheetPolynomial a 1 pt (d:ℝ)
      let ξ := field.frequency pt
      let b := field.angular.right pt
      let C := fun l => lift (b l)
      let L := fun l => registeredGaugeSlope ξ (b l) (C l) (lift ξ)
      let c := registeredGaugeSignal g χ false
      let s := registeredGaugeSignal g χ true
      let R₀ := registeredGaugeProfile c s d (C 0) (C 1) (L 0) (L 1)
      let R₁ := registeredGaugeProfile s (-c) d (C 0) (C 1) (L 0) (L 1)
      fun y => registeredGaugeCorrection R₀ R₁ ξ d y u v
    let J := degree+1+m
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ slots : ℕ, ∀ rule : RadialFixedMomentPacket arity degree slots,
      let Q := Eᵣ.radialSiteMomentAtoms Rᵣ order i arity selected rule
      Q.count = slots ∧ ∀ y ∈ Z,
        let jets := fun θ => iteratedFDeriv ℝ m (correction θ) y
        ‖Q.read jets - ∫ θ, jets θ ∂(Eᵣ.gaussian Rᵣ order i).law₀‖ ≤
          (radialMomentHaar arity).real univ *
            (2*(m.factorial:ℝ)*((J.factorial:ℝ)*fee*(max 1 cost)^J*coord^J)*
              coord^(degree+1)/(degree.factorial:ℝ))*P.samplingRadius^(degree+1) := by
  intro P field lift correction J
  obtain ⟨read,sm,recover⟩ := Eᵣ.registered_radial_reader Rᵣ i a arity selected z hz paid
  let point := radialMomentCommonRead P.sheet P.arity arity selected
  let L := registeredJointLift (site:=site) (owner i.val) z
  let response := registeredJointGaugeResponse read L χ d u v
  have smooth : ContDiff ℝ ∞ response := registered_joint_gauge_smooth read sm L χ sc d u v
  let box := closedBall (0 : JT) cost ×ˢ Z
  have ck : IsCompact box := (isCompact_closedBall _ _).prod compact
  obtain ⟨fee,nn,cap⟩ := exists_compact_coefficient_jet_price (fun _ : Unit => box)
    (fun _ => ck) (fun _ => response) (fun _ _ _ => smooth.contDiffAt) 0 J
  refine ⟨fee,nn,?_⟩
  intro slots rule Q
  refine ⟨rfl,?_⟩
  intro y hy jets
  have law : MeasurePreserving point (radialMomentHaar arity) (Eᵣ.gaussian Rᵣ order i).law₀ :=
    radialMomentCommonRead_law P.sheet P.arity arity selected
  have coordinate (θ : radialMomentBody arity) :
      radialMomentSheetProjection a (congrFun selected a) θ.val = (point θ).val a :=
    (radialMomentSheet_cast a (congrFun selected a) θ.val).trans
      (radialMomentCommonRead_coordinate P.sheet P.arity arity selected θ a).symm
  have window : z ∈ P.window := (Rᵣ i.val).subset hz
  obtain ⟨_,_,_,valid⟩ := paid a z window
  let raw := fun θ : radialMomentBody arity => fun t : ℝ =>
    field.gaussianParameters z (t • (point θ).val a)
  have price (θ : radialMomentBody arity) (t : ℝ) (ht : t ∈ Icc (0:ℝ) P.samplingRadius)
      (k : ℕ) (hk : k ≤ J) :
      ‖iteratedFDeriv ℝ k response (raw θ t,y)‖ ≤ fee := by
    have size : ‖raw θ t‖ ≤ cost := by
      simpa only [norm_iteratedFDeriv_zero] using
        (valid (P.key a (point θ)) t ht).2 0 (Nat.zero_le _)
    exact cap () k hk _ ⟨Metric.mem_closedBall.mpr (by rwa [dist_zero_right]),hy⟩
  have bought := paid.radial_moment_response rule a (congrFun selected a)
    (fun _ hθ => hθ) z window (d:ℝ) coord one forward backward response smooth y fee nn
    (fun θ t ht k hk => by
      try dsimp only
      rw [P.sheetPolynomial_parameters,coordinate]
      exact price θ t ht k hk)
  try dsimp only at bought
  simp only [P.sheetPolynomial_parameters,coordinate] at bought
  let actual := fun θ : radialMomentBody arity => jets (point θ)
  have matchJets (θ : radialMomentBody arity) :
      iteratedFDeriv ℝ m (fun w => response (raw θ P.samplingRadius,w)) y = actual θ := by
    have same : (fun w => response (raw θ P.samplingRadius,w)) = correction (point θ) := by
      funext w
      dsimp only [response,registeredJointGaugeResponse,raw,MaterialHaarField.gaussianParameters]
      have eq (l : Fin 2) :
          let t := (z,field.offset z + P.samplingRadius • (point θ).val a)
          read (field.frequency t,field.angular.realGround l t) = field.angular.right t l := recover θ l
      rw [eq 0,eq 1]
      dsimp only [correction,registeredGaugeSignal,MaterialHaarRoom.sheetPolynomial]
      simp only [one_smul] <;> rfl
    rw [same]
    rfl
  rw [← law.integral_comp' jets]
  change ‖rule.atoms.read actual - ∫ θ, actual θ ∂(radialMomentHaar arity)‖ ≤ _
  change ‖rule.atoms.read (fun θ => iteratedFDeriv ℝ m
      (fun w => response (raw θ P.samplingRadius,w)) y) -
    ∫ θ, iteratedFDeriv ℝ m (fun w => response (raw θ P.samplingRadius,w)) y
      ∂(radialMomentHaar arity)‖ ≤ _ at bought
  simpa only [matchJets] using bought

#print axioms registered_ground_diagonal
#print axioms registered_joint_reader
#print axioms ReachedGaussianPartition.registered_radial_reader
#print axioms registered_joint_gauge_smooth
#print axioms ReachedGaussianPartition.registered_joint_atoms

end JointGaugeMoments

section JointAngularPrices
open Metric GlobalEmbedding.Upgrade Installation.FirstJetClass

abbrev RegisteredGaugeParameters (n : ℕ) :=
  ℝ × StrongDual ℝ (CriticalEmbedding.E n) × ChartForm (CriticalEmbedding.E n) ×
    ChartForm (CriticalEmbedding.E n) × CriticalEmbedding.E (criticalDim n) ×
    CriticalEmbedding.E (criticalDim n) ×
    (CriticalEmbedding.E n →L[ℝ] CriticalEmbedding.E (criticalDim n)) ×
    (CriticalEmbedding.E n →L[ℝ] CriticalEmbedding.E (criticalDim n))

local notation "JQ" => RegisteredGaugeParameters n
local notation "JC" => RegisteredGaugeParameters n × ℝ × StrongDual ℝ (CriticalEmbedding.E n)
local notation "JW" => (RegisteredGaugeParameters n × ℝ × StrongDual ℝ (CriticalEmbedding.E n)) × CriticalEmbedding.E n

private theorem jointGrowthFst {T V W : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : T → V × W} (hf : Function.HasTemperateGrowth f) :
    Function.HasTemperateGrowth (fun t => (f t).1) :=
  (ContinuousLinearMap.fst ℝ V W).hasTemperateGrowth.comp hf

private theorem jointGrowthSnd {T V W : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : T → V × W} (hf : Function.HasTemperateGrowth f) :
    Function.HasTemperateGrowth (fun t => (f t).2) :=
  (ContinuousLinearMap.snd ℝ V W).hasTemperateGrowth.comp hf

private def jointQuadratic (p : JW) : ℝ := p.1.1.2.2.1 p.2 p.2

private def jointBare (im : Bool) (p : JW) : Y :=
  let q := p.1.1
  let t := q.2.2.2.1 p.2 p.2 / 2
  let r := q.2.2.2.2
  let first := q.1 • r.2.1 - r.2.2.1 p.2
  let last := (-q.1) • r.1 - r.2.2.2 p.2
  let c := p.1.2.1 * Real.cos t
  let s := p.1.2.1 * Real.sin t
  if im then s • first - (-c) • last else c • first - s • last

private theorem jointGrowthDerivative {«D» F : Type*} [NormedAddCommGroup «D»] [NormedSpace ℝ «D»]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : «D» → F} (hf : Function.HasTemperateGrowth f) :
    Function.HasTemperateGrowth (fderiv ℝ f) := by
  refine ⟨hf.1.fderiv_right (by simp),?_⟩
  intro j
  obtain ⟨k,C,h⟩ := hf.2 (j+1)
  exact ⟨k,C,fun x ↦ (norm_iteratedFDeriv_fderiv (𝕜 := ℝ)).trans_le (h x)⟩

private theorem jointGrowthApply {«D» G F : Type*} [NormedAddCommGroup «D»] [NormedSpace ℝ «D»]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : «D» → G →L[ℝ] F} {b : «D» → G} (ha : Function.HasTemperateGrowth a)
    (hb : Function.HasTemperateGrowth b) : Function.HasTemperateGrowth (fun t ↦ a t (b t)) :=
  (ContinuousLinearMap.apply ℝ F).flip.bilinear_hasTemperateGrowth ha hb


private theorem jointParameterGrowth :
    Function.HasTemperateGrowth (jointQuadratic (n:=n)) ∧
    ∀ im, Function.HasTemperateGrowth (jointBare (n:=n) im) := by
  have data : Function.HasTemperateGrowth (fun p : JW => p.1) :=
    (ContinuousLinearMap.fst ℝ (JC) X).hasTemperateGrowth
  have y : Function.HasTemperateGrowth (fun p : JW => p.2) :=
    (ContinuousLinearMap.snd ℝ (JC) X).hasTemperateGrowth
  have raw := jointGrowthFst data
  have forms := jointGrowthSnd (jointGrowthSnd raw)
  have tail := jointGrowthSnd forms
  have cols := jointGrowthSnd tail
  have back := jointGrowthSnd cols
  have slopes := jointGrowthSnd back
  have width := jointGrowthFst raw
  have cut := jointGrowthFst (jointGrowthSnd data)
  have first := (width.smul (jointGrowthFst back)).sub (jointGrowthApply (jointGrowthFst slopes) y)
  have last := (width.neg.smul (jointGrowthFst cols)).sub (jointGrowthApply (jointGrowthSnd slopes) y)
  have phase : Function.HasTemperateGrowth (fun p : JW => p.1.1.2.2.2.1 p.2 p.2 / 2) := by
    simp only [div_eq_mul_inv]
    exact (jointGrowthApply (jointGrowthApply (jointGrowthFst tail) y) y).mul (.const _)
  have c := cut.mul (Real.hasTemperateGrowth_cos.comp phase)
  have s := cut.mul (Real.hasTemperateGrowth_sin.comp phase)
  refine ⟨jointGrowthApply (jointGrowthApply (jointGrowthFst forms) y) y,?_⟩
  intro im
  cases im
  · exact (c.smul first).sub (s.smul last)
  · exact (s.smul first).sub (c.neg.smul last)

private def jointDir (p : JW) (u : X) : JW :=
  p.1.2.2 u • (((0,(1,0)),0) : JW) + ((0,(0,0)),u)

private def jointWeightedRow (im : Bool) (u : X) (p : JW) : Y :=
  let «D» := jointDir p u
  let r := fderiv ℝ (jointBare im) p «D» -
    ((1/2:ℝ)*fderiv ℝ jointQuadratic p «D») • jointBare im p
  (p.1.1.1) • r - p.1.1.2.1 u • (if im then -(jointBare false p) else jointBare true p)

private def jointGramPolynomial (u v : X) (p : JW) : ℝ :=
  (1/2:ℝ) * (inner ℝ (jointWeightedRow false u p) (jointWeightedRow false v p) +
    inner ℝ (jointWeightedRow true u p) (jointWeightedRow true v p))

private theorem jointGramGrowth (u v : X) :
    Function.HasTemperateGrowth (jointGramPolynomial u v) := by
  have data : Function.HasTemperateGrowth (fun p : JW => p.1) :=
    (ContinuousLinearMap.fst ℝ (JC) X).hasTemperateGrowth
  have raw := jointGrowthFst data
  obtain ⟨quad,bare⟩ := jointParameterGrowth (n:=n)
  have row (im : Bool) (w : X) : Function.HasTemperateGrowth (jointWeightedRow im w) := by
    have dir : Function.HasTemperateGrowth (fun p : JW => jointDir p w) :=
      ((jointGrowthApply (jointGrowthSnd (jointGrowthSnd data)) (.const w)).smul
        (.const (((0,(1,0)),0) : JW))).add (.const ((0,(0,0)),w))
    have term := (jointGrowthApply (jointGrowthDerivative (bare im)) dir).sub
      (((Function.HasTemperateGrowth.const (1/2:ℝ)).mul
        (jointGrowthApply (jointGrowthDerivative quad) dir)).smul (bare im))
    have other : Function.HasTemperateGrowth
        (fun p : JW => if im then -(jointBare false p) else jointBare true p) := by
      cases im
      · exact bare true
      · exact (bare false).neg
    exact ((jointGrowthFst raw).smul term).sub
      ((jointGrowthApply (jointGrowthFst (jointGrowthSnd raw)) (.const w)).smul other)
  exact (Function.HasTemperateGrowth.const (1/2:ℝ)).mul
    (((innerSL ℝ).bilinear_hasTemperateGrowth (row false u) (row false v)).add
      ((innerSL ℝ).bilinear_hasTemperateGrowth (row true u) (row true v)))

def registeredJointProfile (u v : X) (p : JW) : ℝ :=
  jointGramPolynomial u v p * Real.exp (-jointQuadratic p)

theorem registered_joint_profile_tail (u v : X) (rate cap : ℝ) (positive : 0 < rate)
    (J : ℕ) :
    ContDiff ℝ ∞ (registeredJointProfile u v) ∧
    ∃ fee > 0, ∀ p : JC, ‖p‖ ≤ cap → (∀ y : X, rate*‖y‖^2 ≤ p.1.2.2.1 y y) →
      ∀ y : X, ∀ k ≤ J, ‖iteratedFDeriv ℝ k (registeredJointProfile u v) (p,y)‖ ≤
        fee * Real.exp (-(rate/2)*‖y‖^2) := by
  have a := jointGramGrowth u v
  have b := (jointParameterGrowth (n:=n)).1
  refine ⟨a.1.mul b.1.neg.exp,?_⟩
  let K : Set (JC) := closedBall 0 cap ∩ ⋂ y : X, {p : JC | rate*‖y‖^2 ≤ p.1.2.2.1 y y}
  have ck : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    apply isClosed_iInter
    intro y
    exact isClosed_le continuous_const (show Continuous (fun p : JC => p.1.2.2.1 y y) by fun_prop)
  obtain ⟨fee,pos,bound⟩ := gaussian_mixed_moment (jointGramPolynomial u v) jointQuadratic a b K ck
    positive (fun p hp y => Set.mem_iInter.mp hp.2 y) J 0
  refine ⟨fee,pos,?_⟩
  intro p size floor y k hk
  have hp : p ∈ K := ⟨mem_closedBall.mpr (by rwa [dist_zero_right]),Set.mem_iInter.mpr floor⟩
  simpa only [pow_zero,one_mul] using bound p hp y k hk


private theorem jointPartial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : JW → V) (sm : ContDiff ℝ ∞ f) (q : JQ) (χ : X → ℝ) (reg : ContDiff ℝ ∞ χ)
    (y u : X) :
    let p : JW := ((q,χ y,fderiv ℝ χ y),y)
    fderiv ℝ (fun w => f ((q,χ w,fderiv ℝ χ y),w)) y u =
      fderiv ℝ f p (jointDir p u) := by
  intro p
  let ℓ := fderiv ℝ χ y
  have curve := ((hasFDerivAt_const (𝕜:=ℝ) q y).prodMk
    (((reg.differentiable (by simp) y).hasFDerivAt).prodMk
      (hasFDerivAt_const (𝕜:=ℝ) ℓ y))).prodMk (hasFDerivAt_id y)
  have chain := ((sm.differentiable (by simp) p).hasFDerivAt.comp y curve).fderiv
  rw [show (fun w => f ((q,χ w,fderiv ℝ χ y),w)) =
    f ∘ (fun w => ((q,χ w,ℓ),w)) from rfl,chain,ContinuousLinearMap.comp_apply]
  congr 1
  simp [jointDir,p,ℓ]

private def jointWave (q : JQ) (χ : X → ℝ) (im : Bool) (w : X) : Y :=
  Real.exp (-(q.2.2.1 w w)/2) • jointBare im ((q,χ w,0),w)

private theorem jointWaveRow (q : JQ) (χ : X → ℝ) (reg : ContDiff ℝ ∞ χ)
    (y u : X) (im : Bool) :
    let p : JW := ((q,χ y,fderiv ℝ χ y),y)
    let a := jointWave q χ im
    let b := if im then -(jointWave q χ false) else jointWave q χ true
    q.1 • fderiv ℝ a y u - q.2.1 u • b y =
      Real.exp (-(jointQuadratic p)/2) • jointWeightedRow im u p := by
  intro p a b
  let Q := fun w => q.2.2.1 w w
  let amp := fun w => Real.exp (-(Q w)/2)
  let base := fun w => jointBare im ((q,χ w,fderiv ℝ χ y),w)
  have sq : ContDiff ℝ ∞ Q := (q.2.2.1.contDiff.clm_apply contDiff_id)
  obtain ⟨quad,bare⟩ := jointParameterGrowth (n:=n)
  have sb : ContDiff ℝ ∞ base :=
    (bare im).1.comp ((contDiff_const.prodMk (reg.prodMk contDiff_const)).prodMk contDiff_id)
  have sa : ContDiff ℝ ∞ amp := (sq.neg.div_const 2).exp
  have der : fderiv ℝ amp y u = amp y * (-(fderiv ℝ jointQuadratic p (jointDir p u))/2) := by
    have same : fderiv ℝ Q y u = fderiv ℝ jointQuadratic p (jointDir p u) :=
      jointPartial jointQuadratic quad.1 q χ reg y u
    rw [← same]
    have h := (((sq.differentiable (by simp) y).hasFDerivAt.neg).div_const (2:ℝ)).exp
    change HasFDerivAt amp _ y at h
    rw [h.fderiv]
    simp [amp,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  have db : fderiv ℝ base y u = fderiv ℝ (jointBare im) p (jointDir p u) :=
    jointPartial _ (bare im).1 q χ reg y u
  have phase : b y = amp y • (if im then -(jointBare false p) else jointBare true p) := by
    cases im
    · rfl
    · simp only [b,if_true,Pi.neg_apply,smul_neg]; rfl
  have eq : a = fun w => amp w • base w := rfl
  rw [phase,eq,fderiv_fun_smul (sa.differentiable (by simp) y) (sb.differentiable (by simp) y)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,der,db]
  rw [show base y = jointBare im p from rfl]
  change _ = amp y • (q.1 • (fderiv ℝ (jointBare im) p (jointDir p u) -
      ((1/2:ℝ)*fderiv ℝ jointQuadratic p (jointDir p u)) • jointBare im p) -
    q.2.1 u • (if im then -(jointBare false p) else jointBare true p))
  module


set_option maxHeartbeats 4500000 in
/-- Exact factorization on the original correction, including both mask
derivatives. The external width square is not part of the tail price. -/
theorem registered_joint_profile_eq (d : Pos) (ξ : StrongDual ℝ X)
    (H K : ChartForm X) (C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y)
    (χ : X → ℝ) (reg : ContDiff ℝ ∞ χ) (u v y : X) :
    let q : JQ := ((d:ℝ),ξ,H,K,C₀,C₁,L₀,L₁)
    let c := fun w => χ w * Real.exp (-(H w w)/2) * Real.cos (K w w/2)
    let s := fun w => χ w * Real.exp (-(H w w)/2) * Real.sin (K w w/2)
    let P := registeredGaugeProfile c s d C₀ C₁ L₀ L₁
    let Q := registeredGaugeProfile s (-c) d C₀ C₁ L₀ L₁
    registeredGaugeCorrection P Q ξ d y u v =
      registeredJointProfile u v ((q,χ y,fderiv ℝ χ y),y) := by
  intro q c s P Q
  let p : JW := ((q,χ y,fderiv ℝ χ y),y)
  let e := Real.exp (-(jointQuadratic p)/2)
  have real : P = jointWave q χ false := by
    funext w
    simp only [P,registeredGaugeProfile,c,s,jointWave,jointBare,q,Bool.false_eq_true,if_false]
    module
  have imag : Q = jointWave q χ true := by
    funext w
    simp only [Q,registeredGaugeProfile,Pi.neg_apply,c,s,jointWave,jointBare,q,if_true]
    module
  have r (w : X) : registeredGaugeRow P Q ξ d y w = e • jointWeightedRow false w p := by
    rw [real,imag]
    exact jointWaveRow q χ reg y w false
  have t (w : X) : registeredGaugeRow Q (-P) ξ d y w = e • jointWeightedRow true w p := by
    rw [real,imag]
    exact jointWaveRow q χ reg y w true
  have sq : Real.exp (-jointQuadratic p) = e^2 := by
    dsimp only [e]
    rw [sq,← Real.exp_add]
    congr 1
    ring
  change _ = registeredJointProfile u v p
  simp only [registeredGaugeCorrection,r,t,real_inner_smul_left,real_inner_smul_right,
    registeredJointProfile,jointGramPolynomial,sq]
  ring

#print axioms registered_joint_profile_eq
#print axioms registered_joint_profile_tail

theorem jointLinearPrice {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : E →L[ℝ] F) (hn : ‖L‖ ≤ 1) (f : F → V) (reg : ContDiff ℝ ∞ f)
    (b : F) (x : E) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun t => f (b+L t)) x‖ ≤ ‖iteratedFDeriv ℝ j f (b+L x)‖ := by
  let g := fun v => f (b+v)
  have hg : ContDiff ℝ ∞ g := reg.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ j (g ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hg x (by simp : (j:ℕ∞ω) ≤ ∞)]
  apply ((iteratedFDeriv ℝ j g (L x)).norm_compContinuousLinearMap_le (fun _ => L)).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hn)).trans
  rw [show iteratedFDeriv ℝ j g (L x) = iteratedFDeriv ℝ j f (b+L x) from
    iteratedFDeriv_comp_add_left j b (L x)]

set_option maxHeartbeats 8500000 in
/-- The fee is selected before center geometry, width, mask, observation
and angular parameters. Positive derivatives alone are charged on the
unbounded offset coordinate. -/
theorem registered_joint_compact_tail
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (G : A × RadialGaussianTuple n → JQ) (smooth : ContDiff ℝ ∞ G)
    (u v : X) (rate cap mask : ℝ) (positive : 0 < rate) (J : ℕ) :
    ∃ fee > 0, ∀ a : A, ‖a‖ ≤ cap → ∀ χ : X → ℝ,
      ForcingJet (J+1) ⟨1,one_pos⟩ univ univ χ mask →
      let f := fun t : RadialGaussianTuple n × X =>
        registeredJointProfile u v ((G (a,t.1),χ t.2,fderiv ℝ χ t.2),t.2)
      ContDiff ℝ ∞ f ∧ ∀ p : RadialGaussianTuple n, ‖p‖ ≤ cap →
        (∀ y : X, rate*‖y‖^2 ≤ (G (a,p)).2.2.1 y y) →
        ∀ y : X, ∀ j ≤ J, ‖iteratedFDeriv ℝ j f (p,y)‖ ≤ fee * Real.exp (-(rate/2)*‖y‖^2) := by
  let box := closedBall (0 : A × RadialGaussianTuple n) cap
  obtain ⟨B,_,bound⟩ := exists_compact_coefficient_jet_price (fun _ : Unit => box)
    (fun _ => isCompact_closedBall _ _) (fun _ => G) (fun _ _ _ => smooth.contDiffAt) 0 J
  let L := max 1 (max B mask)
  have one : 1 ≤ L := le_max_left _ _
  obtain ⟨reg,F,fp,tail⟩ := registered_joint_profile_tail u v rate L positive J
  have lp : 0 < L := zero_lt_one.trans_le one
  refine ⟨(J.factorial:ℝ)*F*L^J,by positivity,?_⟩
  intro a ha χ jet f
  let T := RadialGaussianTuple n × X
  let geom := fun t : T => G (a,t.1)
  let cut := fun t : T => (χ t.2,fderiv ℝ χ t.2)
  let g := fun t : T => ((geom t,cut t),t.2)
  have cs := contDiffOn_univ.mp jet.smooth
  have ds := cs.fderiv_right (m:=∞) (by simp)
  have gs : ContDiff ℝ ∞ geom := smooth.comp (contDiff_const.prodMk contDiff_fst)
  have ms : ContDiff ℝ ∞ cut := (cs.comp contDiff_snd).prodMk (ds.comp contDiff_snd)
  have sg : ContDiff ℝ ∞ g := (gs.prodMk ms).prodMk contDiff_snd
  refine ⟨reg.comp sg,?_⟩
  intro p hp floor y j hj
  let x : T := (p,y)
  let fst := ContinuousLinearMap.fst ℝ (RadialGaussianTuple n) X
  let snd := ContinuousLinearMap.snd ℝ (RadialGaussianTuple n) X
  have ns : ‖snd‖ ≤ 1 := ContinuousLinearMap.norm_snd_le _ _ _
  let ins := (ContinuousLinearMap.inr ℝ A (RadialGaussianTuple n)).comp fst
  have ni : ‖ins‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro t
    change max ‖(0:A)‖ ‖t.1‖ ≤ 1*max ‖t.1‖ ‖t.2‖
    simp
  have mem : (a,p) ∈ box := mem_closedBall.mpr (by rw [dist_zero_right];exact max_le ha hp)
  have first (k) (hk : k ≤ J) : ‖iteratedFDeriv ℝ k geom x‖ ≤ B := by
    have e := jointLinearPrice ins ni G smooth (a,0) x k
    have eq (t : T) : (a,0) + ins t = (a,t.1) := by simp [ins,fst]
    simp only [eq] at e
    exact e.trans (bound () k hk _ mem)
  have small (k) (hk : k ≤ J+1) : ‖iteratedFDeriv ℝ k χ y‖ ≤ mask := by
    simpa only [one_pow,one_mul] using jet.budget.2.2 k hk y (mem_univ _)
  have part (k) (hk : k ≤ J) : ‖iteratedFDeriv ℝ k cut x‖ ≤ mask := by
    change ‖iteratedFDeriv ℝ k (fun t => ((χ ∘ snd) t,(fderiv ℝ χ ∘ snd) t)) x‖ ≤ mask
    rw [iteratedFDeriv_prodMk (cs.comp snd.contDiff).contDiffAt (ds.comp snd.contDiff).contDiffAt
      (by simp : (k:ℕ∞ω) ≤ ∞),ContinuousMultilinearMap.opNorm_prod]
    apply max_le
    · simpa only [zero_add] using
        (jointLinearPrice snd ns χ cs 0 x k).trans (by simpa only [zero_add] using small k (by omega) :
          ‖iteratedFDeriv ℝ k χ (0+snd x)‖ ≤ mask)
    · have h : ‖iteratedFDeriv ℝ k (fderiv ℝ χ) y‖ ≤ mask := by
        rw [norm_iteratedFDeriv_fderiv]
        exact small _ (by omega)
      simpa only [zero_add] using
        (jointLinearPrice snd ns _ ds 0 x k).trans (by simpa only [zero_add] using h :
          ‖iteratedFDeriv ℝ k (fderiv ℝ χ) (0+snd x)‖ ≤ mask)
  have raw (k) (hk : k ≤ J) : ‖iteratedFDeriv ℝ k (fun t => (geom t,cut t)) x‖ ≤ L := by
    rw [iteratedFDeriv_prodMk gs.contDiffAt ms.contDiffAt
      (by simp : (k:ℕ∞ω) ≤ ∞),ContinuousMultilinearMap.opNorm_prod]
    exact (max_le_max (first k hk) (part k hk)).trans (le_max_right _ _)
  have size : ‖(geom x,cut x)‖ ≤ L := by
    simpa only [norm_iteratedFDeriv_zero] using raw 0 (Nat.zero_le _)
  have innerB (k) (pos : 1 ≤ k) (hk : k ≤ j) :
      (1:ℝ)^k*‖iteratedFDeriv ℝ k g x‖ ≤ L := by
    change (1:ℝ)^k*‖iteratedFDeriv ℝ k (fun t => ((geom t,cut t),snd t)) x‖ ≤ L
    rw [one_pow,one_mul,iteratedFDeriv_prodMk (gs.prodMk ms).contDiffAt snd.contDiff.contDiffAt
      (by simp : (k:ℕ∞ω) ≤ ∞),ContinuousMultilinearMap.opNorm_prod]
    apply max_le (raw k (hk.trans hj))
    apply le_trans _ one
    cases k with
    | zero => omega
    | succ k => cases k with
      | zero => simpa only [norm_iteratedFDeriv_one,snd.fderiv] using ns
      | succ k =>
        have fixed : fderiv ℝ (snd : T → X) = fun _ => snd := funext fun _ => snd.fderiv
        rw [← norm_iteratedFDeriv_fderiv,fixed,iteratedFDeriv_succ_const,norm_zero]
        exact zero_le_one
  have e := ground_composite_jet (registeredJointProfile u v) g x J j hj reg sg
    (v:=1) one_pos one (fun k hk => tail _ size floor y k (hk.trans hj)) innerB
  rw [one_pow,one_mul] at e
  exact e.trans_eq (by ring)

#print axioms registered_joint_compact_tail

end JointAngularPrices

section JointAxisPrice

open Metric GlobalEmbedding.Upgrade Installation.FirstJetClass

abbrev RegisteredGaugeAxis (n : ℕ) :=
  ℝ × CriticalEmbedding.E n × (CriticalEmbedding.E n →L[ℝ] CriticalEmbedding.E n →L[ℝ]
    CriticalEmbedding.E (criticalDim n)) ×
    (StrongDual ℝ (CriticalEmbedding.E n) →L[ℝ] CriticalEmbedding.E (criticalDim n))

local notation "JA" => RegisteredGaugeAxis n
local notation "JH" => CriticalEmbedding.E n →L[ℝ] CriticalEmbedding.E n →L[ℝ] CriticalEmbedding.E (criticalDim n)
local notation "JZ" => RegisteredGaugeAxis n × RadialGaussianTuple n

/-- Reciprocal of the fixed axis coordinate is used only on its original
radial interval. The column being read already includes the slope. -/
def registeredAxisRight (inv : ℝ → ℝ) (q : X) (H : JH)
    (ξ : StrongDual ℝ X) (N : Y) : StrongDual ℝ X :=
  let w := inv (ξ q) • q
  (2:ℝ) • (innerSL ℝ N).comp (H w) - inner ℝ N (H w w) • ξ

theorem registered_axis_right (inv : ℝ → ℝ) (q : X) (H : JH)
    (ξ b : StrongDual ℝ X) (N : Y) (unit : inv (ξ q) * ξ q = 1)
    (pair : ∀ u v : X, inner ℝ (H u v) N = (1/2:ℝ) * (ξ u*b v + ξ v*b u)) :
    registeredAxisRight inv q H ξ N = b := by
  let w := inv (ξ q) • q
  have test : ξ w = 1 := by rw [show ξ w = inv (ξ q) * ξ q from map_smul ξ _ _,unit]
  apply ContinuousLinearMap.ext
  intro v
  change 2 * inner ℝ N (H w v) - inner ℝ N (H w w) * ξ v = b v
  rw [real_inner_comm N (H w v),real_inner_comm N (H w w),pair,pair,test]
  ring

def registeredAxisParameters (inv : ℝ → ℝ) (p : JZ) : RegisteredGaugeParameters n :=
  let ξ := p.2.1
  let lift := p.1.2.2.2
  let read := registeredAxisRight inv p.1.2.1 p.1.2.2.1 ξ
  let b := read p.2.2.2.2.1
  let c := read p.2.2.2.2.2
  let L := fun t => registeredGaugeSlope ξ t (lift t) (lift ξ)
  (p.1.1,ξ,p.2.2.1,p.2.2.2.1,lift b,lift c,L b,L c)

set_option maxHeartbeats 4500000 in
theorem registered_axis_parameters_smooth (inv : ℝ → ℝ) (reg : ContDiff ℝ ∞ inv) :
    ContDiff ℝ ∞ (registeredAxisParameters (n:=n) inv) := by
  let ξ := fun p : JZ => p.2.1
  let q := fun p : JZ => p.1.2.1
  let H := fun p : JZ => p.1.2.2.1
  let lift := fun p : JZ => p.1.2.2.2
  let w := fun p => inv (ξ p (q p)) • q p
  have sf : ContDiff ℝ ∞ ξ := contDiff_snd.fst
  have sq : ContDiff ℝ ∞ q := contDiff_fst.snd.fst
  have sh : ContDiff ℝ ∞ H := contDiff_fst.snd.snd.fst
  have sl : ContDiff ℝ ∞ lift := contDiff_fst.snd.snd.snd
  have sw : ContDiff ℝ ∞ w := (reg.comp (sf.clm_apply sq)).smul sq
  have read (f : JZ → Y) (sm : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun p => registeredAxisRight inv (q p) (H p) (ξ p) (f p)) :=
    ((((innerSL ℝ).contDiff.comp sm).clm_comp (sh.clm_apply sw)).const_smul (2:ℝ)).sub
      ((sm.inner ℝ ((sh.clm_apply sw).clm_apply sw)).smul sf)
  have slope (f : JZ → StrongDual ℝ X) (sm : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun p => registeredGaugeSlope (ξ p) (f p) (lift p (f p)) (lift p (ξ p))) :=
    ((((ContinuousLinearMap.smulRightL ℝ X Y).contDiff.comp sf).clm_apply (sl.clm_apply sm)).add
      (((ContinuousLinearMap.smulRightL ℝ X Y).contDiff.comp sm).clm_apply
        (sl.clm_apply sf))).const_smul (1/2:ℝ)
  have sb := read _ contDiff_snd.snd.snd.snd.fst
  have sc := read _ contDiff_snd.snd.snd.snd.snd
  exact contDiff_fst.fst.prodMk (sf.prodMk (contDiff_snd.snd.fst.prodMk
    (contDiff_snd.snd.snd.fst.prodMk ((sl.clm_apply sb).prodMk ((sl.clm_apply sc).prodMk
      ((slope _ sb).prodMk (slope _ sc)))))))

def registeredAxisResponse (inv : ℝ → ℝ) (a : JA) (χ : X → ℝ) (u v : X)
    (t : RadialGaussianTuple n × X) : ℝ :=
  registeredJointProfile u v ((registeredAxisParameters inv (a,t.1),χ t.2,fderiv ℝ χ t.2),t.2)

theorem registered_axis_uniform (u v : X) (rate cap mask rad : ℝ) (positive : 0 < rate)
    (J : ℕ) :
    ∃ inv : ℝ → ℝ, (∀ s ∈ Icc 1 (1+rad), inv s * s = 1) ∧
    ∃ fee > 0, ∀ a : JA, ‖a‖ ≤ cap → ∀ χ : X → ℝ,
      ForcingJet (J+1) ⟨1,one_pos⟩ univ univ χ mask →
      let f := registeredAxisResponse inv a χ u v
      ContDiff ℝ ∞ f ∧ ∀ p : RadialGaussianTuple n, ‖p‖ ≤ cap →
        (∀ y : X, rate*‖y‖^2 ≤ p.2.1 y y) →
        ∀ y : X, ∀ j ≤ J, ‖iteratedFDeriv ℝ j f (p,y)‖ ≤ fee * Real.exp (-(rate/2)*‖y‖^2) := by
  obtain ⟨inv,sm,unit⟩ := jointSmoothInverse (K:=Icc 1 (1+rad)) isCompact_Icc
    (fun hit => by linarith [hit.1])
  exact ⟨inv,unit,registered_joint_compact_tail _ (registered_axis_parameters_smooth inv sm)
    u v rate cap mask positive J⟩


def registeredAxisLift (T : X →L[ℝ] Y) : StrongDual ℝ X →L[ℝ] Y :=
  (freeGramRightInverse T).comp (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap

def registeredAxisAt {site : Site} (i : L) (d : Pos) (q z : X) : JA :=
  let F := site.reference ∘ ((site.chart i).symm : X → M)
  ((d:ℝ),q,(site.scale:ℝ)⁻¹ • ShapeResponse.rawHessian F z,
    registeredAxisLift ((site.scale:ℝ)⁻¹ • fderiv ℝ F z))

theorem registered_axis_size {site : Site} (i : L) (d : Pos) (q z : X)
    {B W α : ℝ} (ha : 0 < α) (small : (d:ℝ) ≤ 1) (bounded : ‖q‖ ≤ B) :
    let F := site.reference ∘ ((site.chart i).symm : X → M)
    (site.scale:ℝ)⁻¹ • fderiv ℝ F z ∈ firstJets W α →
    ‖(site.scale:ℝ)⁻¹ • ShapeResponse.rawHessian F z‖ ≤ max 1 W →
    ‖registeredAxisAt (site:=site) i d q z‖ ≤ max 1 (max B (max (max 1 W) α⁻¹)) := by
  intro F floor hess
  have low : ‖(d:ℝ)‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos d.property]
  refine max_le_max low (max_le_max bounded (max_le_max hess ?_))
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr ha.le)
  intro b
  exact (norm_dualTangentLift_le floor ha b).trans_eq (by rw [div_eq_inv_mul])

set_option maxHeartbeats 5000000 in
theorem ReachedGaussianPartition.registered_axis_read (i : ↥E₀.labels)
    (a : Fin (R i.val).packet.count) (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (θ : (R i.val).packet.commonBody) (d : Pos) (q : X) (inv : ℝ → ℝ) :
    let P := (R i.val).packet
    let field := P.original a
    let shift := P.samplingRadius • (P.key a θ).val
    let pt := (z,field.offset z + shift)
    let ξ := field.frequency pt
    let b := field.angular.right pt
    let c := registeredSlowColumn (site:=site) (owner i.val) z
    let s := fun l => registeredGaugeSlope ξ (b l) (c (b l)) (c ξ)
    let m := P.sheetPolynomial a 1 pt (d:ℝ)
    inv (ξ q) * ξ q = 1 →
    registeredAxisParameters inv (registeredAxisAt (site:=site) (owner i.val) d q z,
      field.gaussianParameters z shift) =
      ((d:ℝ),ξ,m.damping,m.chirp,c (b 0),c (b 1),s 0,s 1) := by
  intro P field shift pt ξ b c s m unit
  let F := site.reference ∘ ((site.chart (owner i.val)).symm : X → M)
  let A := (site.scale:ℝ)⁻¹ • ShapeResponse.rawHessian F z
  let T := (site.scale:ℝ)⁻¹ • fderiv ℝ F z
  let lift := registeredAxisLift T
  let N := fun k => field.angular.realGround k pt
  have right (k : Fin 2) : registeredAxisRight inv q A ξ (N k) = site.slope • b k := by
    refine registered_axis_right inv q A ξ _ _ unit ?_
    intro u t
    have pair := field.angular.realGround_hessian_pairing k
      (field.inside z ((R i.val).subset hz) (P.key a θ)) u t
    change ((site.scale:ℝ)*site.slope)⁻¹ * inner ℝ (ShapeResponse.rawHessian F z u t) (N k) =
      (1/2:ℝ)*(ξ u*b k t+ξ t*b k u) at pair
    change inner ℝ ((site.scale:ℝ)⁻¹ • ShapeResponse.rawHessian F z u t) (N k) =
      (1/2:ℝ)*(ξ u*(site.slope*b k t)+ξ t*(site.slope*b k u))
    rw [real_inner_smul_left]
    calc
      _ = site.slope * (((site.scale:ℝ)*site.slope)⁻¹ * inner ℝ (ShapeResponse.rawHessian F z u t) (N k)) :=
        by field_simp [site.slope_ne,site.scale.property.ne']
      _ = _ := by rw [pair]; ring
  have value (β : StrongDual ℝ X) : lift (site.slope • β) = c β := map_smul lift site.slope β
  have slope (k) :
      registeredGaugeSlope ξ (site.slope • b k) (c (b k)) (lift ξ) = s k := by
    change _ = registeredGaugeSlope ξ (b k) (c (b k)) (site.slope • lift ξ)
    apply ContinuousLinearMap.ext
    intro u
    simp only [registeredGaugeSlope,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul,smul_smul,mul_comm]
  let r := fun k => registeredAxisRight inv q A ξ (N k)
  have eq : (m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0)))) =
      field.gaussianParameters z shift := P.sheetPolynomial_parameters a z shift (d:ℝ)
  have raw : field.gaussianParameters z shift = (ξ,m.damping,m.chirp,N 0,N 1) := by
    rw [← eq]
    simp only [m,MaterialHaarRoom.sheetPolynomial,one_smul] <;> rfl
  rw [raw]
  change ((d:ℝ),ξ,m.damping,m.chirp,lift (r 0),lift (r 1),
    registeredGaugeSlope ξ (r 0) (lift (r 0)) (lift ξ),
    registeredGaugeSlope ξ (r 1) (lift (r 1)) (lift ξ)) = _
  simp only [r,right,value,slope]


set_option maxHeartbeats 13500000 in
/-- This price precedes the realized reference, both widths, center, mask,
angular atoms and offset. Its only input from the radial coordinate chart
is the fixed axis already chosen for the entire sheet. -/
theorem registered_axis_moment_price (u v : X) (degree m : ℕ)
    (rate value B W α rad amp : ℝ) (positive : 0 < rate) (ha : 0 < α) :
    ∃ fee > 0, ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      {hosts : L → Type*} {r : ℝ}
      (Rᵣ : ∀ xm : M, OriginalSpatialSiteRoom (h:=h) (Hh:=hosts (owner xm)) site (owner xm)
        tensor metric (nativeRadialLaws (fun _ k => (volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) r xm)
      (Eᵣ : ReachedGaussianPartition Rᵣ)
      (order : ℕ) (i : ↥Eᵣ.labels) (a : Fin (Rᵣ i.val).packet.count)
      (arity : Fin (Rᵣ i.val).packet.count → ℕ)
      (selected : (Rᵣ i.val).packet.arity = fun j => arity j+1)
      (z : X) (hz : z ∈ (Eᵣ.equation Rᵣ i).domain) (cost coord : ℝ)
      (d w : Pos) (ρ : ℝ) (q : X),
    let P := (Rᵣ i.val).packet
    let field := P.original a
    let J := degree+1+m
    let F := site.reference ∘ ((site.chart (owner i.val)).symm : X → M)
    let mask := materialChartPart (site.chart (owner i.val)) (Eᵣ.amplitude Rᵣ i)
    let χ := fun y => mask (z+(d:ℝ) • y)*(Rᵣ i.val).ground.cut (ρ • y)
    P.FrozenAngularJets J cost →
    P.PolynomialGaussianBounds P.samplingRadius rate value →
    1 ≤ coord →
    ‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖ ≤ coord →
    ‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖ ≤ coord →
    (Rᵣ i.val).ground.cut = physicalGroundCutoff n →
    (d:ℝ) ≤ 1 → (d:ℝ) ≤ w → Eᵣ.PhysicalBumps Rᵣ w → ρ ∈ Icc 0 1 →
    materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1) ≤ amp →
    (site.scale:ℝ)⁻¹ • fderiv ℝ F z ∈ firstJets W α →
    ‖(site.scale:ℝ)⁻¹ • ShapeResponse.rawHessian F z‖ ≤ max 1 W →
    ‖q‖ ≤ B →
    (∀ θ : P.commonBody, field.frequency
      (z,field.offset z + P.samplingRadius • θ.val a) q ∈ Icc 1 (1+rad)) →
    let lift := registeredSlowColumn (site:=site) (owner i.val) z
    let correction := fun θ : P.commonBody =>
      let pt := (z,field.offset z + P.samplingRadius • θ.val a)
      let g := P.sheetPolynomial a 1 pt (d:ℝ)
      let ξ := field.frequency pt
      let b := field.angular.right pt
      let C := fun l => lift (b l)
      let L := fun l => registeredGaugeSlope ξ (b l) (C l) (lift ξ)
      let c := registeredGaugeSignal g χ false
      let s := registeredGaugeSignal g χ true
      let R₀ := registeredGaugeProfile c s d (C 0) (C 1) (L 0) (L 1)
      let R₁ := registeredGaugeProfile s (-c) d (C 0) (C 1) (L 0) (L 1)
      fun y => registeredGaugeCorrection R₀ R₁ ξ d y u v
    ∀ slots : ℕ, ∀ rule : RadialFixedMomentPacket arity degree slots,
      let Q := Eᵣ.radialSiteMomentAtoms Rᵣ order i arity selected rule
      Q.count = slots ∧ ∀ y : X,
        let jets := fun θ => iteratedFDeriv ℝ m (correction θ) y
        ‖Q.read jets - ∫ θ, jets θ ∂(Eᵣ.gaussian Rᵣ order i).law₀‖ ≤
          (radialMomentHaar arity).real univ *
            (2*(m.factorial:ℝ)*((J.factorial:ℝ)*(fee*Real.exp (-(rate/2)*‖y‖^2))*(max 1 cost)^J*coord^J)*
              coord^(degree+1)/(degree.factorial:ℝ))*P.samplingRadius^(degree+1) := by
  let J := degree+1+m
  let cap := max value (max 1 (max B (max (max 1 W) α⁻¹)))
  let menu := groundParameterMenu n rate value positive
  obtain ⟨cc,cutoff⟩ := growingPrimary_cutoff_price menu.cutoff menu.compactCutoff menu.smoothCutoff (J+1)
  let maskCap := (2:ℝ)^(J+1)*amp*(cc:ℝ)
  obtain ⟨inv,unit,fee,pos,buy⟩ := registered_axis_uniform u v rate cap maskCap rad positive J
  refine ⟨fee,pos,?_⟩
  intro site owner hosts r Rᵣ Eᵣ order i a arity selected z hz cost coord d w ρ q
  intro P field J₀ F mask χ paid early one forward backward cut small within bumps grow
  intro amplitude floor hess bounded axis lift correction slots rule Q
  refine ⟨rfl,?_⟩
  intro y jets
  let param := registeredAxisAt (site:=site) (owner i.val) d q z
  have size : ‖param‖ ≤ cap :=
    (registered_axis_size (site:=site) (owner i.val) d q z ha small bounded floor hess).trans (le_max_right _ _)
  have hm := (Eᵣ.charged_offset_mask_price Rᵣ i (J+1) w d within bumps site.smallScale z univ).increase amplitude
  have mc : ForcingJet (J+1) ⟨1,one_pos⟩ univ univ χ maskCap := by
    apply ForcingJet.congr isOpen_univ Subset.rfl
      (ForcingJet.product isOpen_univ Subset.rfl hm (cutoff ρ grow univ))
    intro t _
    dsimp only [χ]
    rw [cut] <;> rfl
  have sc := contDiffOn_univ.mp mc.smooth
  let response := registeredAxisResponse inv param χ u v
  obtain ⟨smooth,price⟩ := buy param size χ mc
  let point := radialMomentCommonRead P.sheet P.arity arity selected
  have law : MeasurePreserving point (radialMomentHaar arity) (Eᵣ.gaussian Rᵣ order i).law₀ :=
    radialMomentCommonRead_law P.sheet P.arity arity selected
  have coordinate (θ : radialMomentBody arity) :
      radialMomentSheetProjection a (congrFun selected a) θ.val = (point θ).val a :=
    (radialMomentSheet_cast a (congrFun selected a) θ.val).trans
      (radialMomentCommonRead_coordinate P.sheet P.arity arity selected θ a).symm
  have window : z ∈ P.window := (Rᵣ i.val).subset hz
  let raw := fun θ : radialMomentBody arity => fun t : ℝ =>
    field.gaussianParameters z (t • (point θ).val a)
  have bought := paid.radial_moment_response rule a (congrFun selected a)
    (fun _ hθ => hθ) z window (d:ℝ) coord one forward backward response smooth y
    (fee*Real.exp (-(rate/2)*‖y‖^2)) (mul_nonneg pos.le (Real.exp_pos _).le)
    (fun θ t ht k hk => by
      try dsimp only
      rw [coordinate]
      obtain ⟨damping,norm⟩ := early z window a t ht ⟨(point θ).val a,(point θ).property a (mem_univ a)⟩ (d:ℝ)
      exact price _ (norm.trans (le_max_left _ _)) damping y k hk)
  try dsimp only at bought
  simp only [P.sheetPolynomial_parameters,coordinate] at bought
  let actual := fun θ : radialMomentBody arity => jets (point θ)
  have matchJets (θ : radialMomentBody arity) :
      iteratedFDeriv ℝ m (fun w => response (raw θ P.samplingRadius,w)) y = actual θ := by
    have same : (fun w => response (raw θ P.samplingRadius,w)) = correction (point θ) := by
      funext w
      let pt := (z,field.offset z+P.samplingRadius • (point θ).val a)
      let g := P.sheetPolynomial a 1 pt (d:ℝ)
      let ξ := field.frequency pt
      let b := field.angular.right pt
      let s := fun l => registeredGaugeSlope ξ (b l) (lift (b l)) (lift ξ)
      have paidAxis : registeredAxisParameters inv (param,raw θ P.samplingRadius) =
          ((d:ℝ),ξ,g.damping,g.chirp,lift (b 0),lift (b 1),s 0,s 1) :=
        Eᵣ.registered_axis_read Rᵣ i a z hz (point θ) d q inv (unit _ (axis (point θ)))
      dsimp only [response,registeredAxisResponse]
      rw [paidAxis]
      exact (registered_joint_profile_eq d ξ g.damping g.chirp (lift (b 0)) (lift (b 1))
        (s 0) (s 1) χ sc u v w).symm
    rw [same] <;> rfl
  rw [← law.integral_comp' jets]
  change ‖rule.atoms.read actual - ∫ θ, actual θ ∂(radialMomentHaar arity)‖ ≤ _
  change ‖rule.atoms.read (fun θ => iteratedFDeriv ℝ m
      (fun w => response (raw θ P.samplingRadius,w)) y) -
    ∫ θ, iteratedFDeriv ℝ m (fun w => response (raw θ P.samplingRadius,w)) y
      ∂(radialMomentHaar arity)‖ ≤ _ at bought
  simpa only [matchJets] using bought

#print axioms registered_axis_uniform
#print axioms ReachedGaussianPartition.registered_axis_read
#print axioms registered_axis_moment_price

end JointAxisPrice

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
