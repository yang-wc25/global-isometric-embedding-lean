import CriticalEmbedding.Feedback.ActualRenewedFirst
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
section ActualPaidPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}

section RegisteredJointCharges

variable {L : Type*} [Fintype L] {h : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "JointSite" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
local notation "JointWeight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "JointLetter" => (ℕ ⊕ ℕ)

variable {site : JointSite} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R)

section RegisteredBoxAlternative
open Set

/-- Compactness in the product topology also allows infinitely many coordinates. -/
theorem registered_box_compact (I : Type*) :
    IsCompact (Set.Icc (0 : I → ℝ) 1) := by
  have eq : Set.Icc (0 : I → ℝ) 1 =
      (Set.univ : Set I).pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext α
    rw [Set.mem_univ_pi]
    exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
  rw [eq]
  exact isCompact_univ_pi fun _ => isCompact_Icc

#print axioms registered_box_compact

variable {I D : Type*} {K : Set (I → ℝ)}

/-- A finite nonempty family has an actual worst test at a minimizing schedule. -/
theorem registered_box_finite_minimum
    (closed : IsClosed K) (inside : K ⊆ Set.Icc (0 : I → ℝ) 1) (live : K.Nonempty)
    (f : D → (I → ℝ) → ℝ) (cont : ∀ t, ContinuousOn (f t) K)
    (T : Finset D) (ne : T.Nonempty) :
    ∃ α ∈ K, ∃ t ∈ T, (∀ s ∈ T, f s α ≤ f t α) ∧
      ∀ β ∈ K, ∃ s ∈ T, f t α ≤ f s β := by
  classical
  have compact := (registered_box_compact I).of_isClosed_subset closed inside
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let val := fun (t : D) (x : K) => f t x.val
  have c (t) : Continuous (val t) :=
    (cont t).comp_continuous continuous_subtype_val (fun x => x.property)
  let worst := fun x : K => T.sup' ne (fun t => val t x)
  have cw : Continuous worst := Continuous.finset_sup'_apply ne fun t _ => c t
  obtain ⟨z,hz⟩ := live
  have somePoint : (Set.univ : Set K).Nonempty := ⟨⟨z,hz⟩,Set.mem_univ _⟩
  obtain ⟨x,_,low⟩ := isCompact_univ.exists_isMinOn somePoint cw.continuousOn
  obtain ⟨t,ht,eq⟩ := Finset.exists_mem_eq_sup' (s:=T) ne (fun i => val i x)
  change worst x = f t x.val at eq
  refine ⟨x.val,x.property,t,ht,?_,?_⟩
  · intro s hs
    exact (Finset.le_sup' (fun i => val i x) hs).trans_eq eq
  intro β hβ
  let y : K := ⟨β,hβ⟩
  obtain ⟨s,hs,same⟩ := Finset.exists_mem_eq_sup' (s:=T) ne (fun i => val i y)
  change worst y = f s β at same
  exact ⟨s,hs,eq.ge.trans ((low (Set.mem_univ y)).trans_eq same)⟩

#print axioms registered_box_finite_minimum

/-- At any target level, either all tests pass at the same schedule or a
finite list forces a strictly positive uniform excess. Only continuity
on the allowed set of schedules is used. -/
theorem registered_box_alternative_at
    (closed : IsClosed K) (inside : K ⊆ Set.Icc (0 : I → ℝ) 1)
    (f : D → (I → ℝ) → ℝ) (cont : ∀ t, ContinuousOn (f t) K) (c : ℝ) :
    (∃ α ∈ K, ∀ t, f t α ≤ c) ∨
      ∃ T : Finset D, ∃ ε : ℝ, 0 < ε ∧ ∀ α ∈ K, ∃ t ∈ T, c+ε < f t α := by
  classical
  by_cases ok : ∃ α ∈ K, ∀ t, f t α ≤ c
  · exact Or.inl ok
  right
  by_cases live : K.Nonempty
  · have compact := (registered_box_compact I).of_isClosed_subset closed inside
    letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
    let U := fun t : D => {x : K | c < f t x.val}
    have opened (t) : IsOpen (U t) :=
      isOpen_lt continuous_const
        ((cont t).comp_continuous continuous_subtype_val (fun x => x.property))
    have cover : (Set.univ : Set K) ⊆ ⋃ t, U t := by
      intro x _
      by_contra missing
      exact ok ⟨x.val,x.property,fun t => le_of_not_gt fun ht =>
        missing (Set.mem_iUnion.mpr ⟨t,ht⟩)⟩
    obtain ⟨T,held⟩ := isCompact_univ.elim_finite_subcover U opened cover
    have hit (α : I → ℝ) (hα : α ∈ K) : ∃ t ∈ T, c < f t α :=
      Set.mem_iUnion₂.mp (held (Set.mem_univ (⟨α,hα⟩ : K)))
    have ne : T.Nonempty := by
      obtain ⟨z,hz⟩ := live
      obtain ⟨t,ht,_⟩ := hit z hz
      exact ⟨t,ht⟩
    obtain ⟨α,hα,t,_,top,least⟩ := registered_box_finite_minimum closed inside live f cont T ne
    obtain ⟨s,hs,bad⟩ := hit α hα
    have gap := bad.trans_le (top s hs)
    refine ⟨T,(f t α-c)/2,half_pos (sub_pos.mpr gap),?_⟩
    intro β hβ
    obtain ⟨u,hu,bound⟩ := least β hβ
    exact ⟨u,hu,lt_of_lt_of_le (by linarith only [gap]) bound⟩
  exact ⟨∅,1,zero_lt_one,fun α hα => (live ⟨α,hα⟩).elim⟩

#print axioms registered_box_alternative_at

theorem registered_box_alternative_on
    (closed : IsClosed K) (inside : K ⊆ Set.Icc (0 : I → ℝ) 1)
    (f : D → (I → ℝ) → ℝ) (cont : ∀ t, ContinuousOn (f t) K) :
    (∃ α ∈ K, ∀ t, f t α ≤ 0) ∨
      ∃ T : Finset D, ∃ ε : ℝ, 0 < ε ∧ ∀ α ∈ K, ∃ t ∈ T, ε < f t α := by
  simpa only [zero_add] using registered_box_alternative_at closed inside f cont 0

#print axioms registered_box_alternative_on

theorem registered_box_alternative
    (f : D → (I → ℝ) → ℝ) (cont : ∀ t, Continuous (f t)) :
    (∃ α ∈ Set.Icc (0 : I → ℝ) 1, ∀ t, f t α ≤ 0) ∨
      ∃ T : Finset D, ∃ ε : ℝ, 0 < ε ∧
        ∀ α ∈ Set.Icc (0 : I → ℝ) 1, ∃ t ∈ T, ε < f t α :=
  registered_box_alternative_on (registered_box_compact I).isClosed
    Set.Subset.rfl f (fun t => (cont t).continuousOn)

#print axioms registered_box_alternative


end RegisteredBoxAlternative

section RegisteredBoxDual
open Set
set_option maxHeartbeats 12000000

/-- Preserve the same positive margin on at most one more test than
the number of independently adjustable densities. -/
theorem registered_box_shrink {I D : Type*} [Fintype I]
    (f : D → (I → ℝ) → ℝ)
    (cv : ∀ t, ConvexOn ℝ (Set.Icc (0 : I → ℝ) 1) (f t))
    (T : Finset D) (ε : ℝ)
    (bad : ∀ r ∈ Set.Icc (0 : I → ℝ) 1, ∃ t ∈ T, ε < f t r) :
    ∃ S : Finset D, S ⊆ T ∧ S.card ≤ Fintype.card I + 1 ∧
      ∀ r ∈ Set.Icc (0 : I → ℝ) 1, ∃ t ∈ S, ε < f t r := by
  classical
  let B := Set.Icc (0 : I → ℝ) 1
  let A := fun t : D => {r ∈ B | f t r ≤ ε}
  have shape : ∀ t ∈ T, Convex ℝ (A t) := fun t _ => (cv t).convex_le ε
  have zero : (0 : I → ℝ) ∈ B := ⟨le_rfl,fun _ => zero_le_one⟩
  obtain ⟨t₀,ht₀,_⟩ := bad 0 zero
  by_contra none
  have small (S : Finset D) (sub : S ⊆ T)
      (card : S.card ≤ Module.finrank ℝ (I → ℝ) + 1) : (⋂ t ∈ S, A t).Nonempty := by
    rw [Module.finrank_pi] at card
    by_contra empty
    refine none ⟨S,sub,card,?_⟩
    intro r hr
    by_contra missing
    apply empty
    exact ⟨r,Set.mem_iInter₂.mpr fun t ht =>
      ⟨hr,le_of_not_gt fun h => missing ⟨t,ht,h⟩⟩⟩
  obtain ⟨r,hr⟩ := Convex.helly_theorem' shape small
  have all : ∀ t ∈ T, r ∈ A t := Set.mem_iInter₂.mp hr
  obtain ⟨t,ht,strict⟩ := bad r (all t₀ ht₀).1
  exact strict.not_ge (all t ht).2

#print axioms registered_box_shrink

/-- A single normalized nonnegative combination keeps even a non-strict
positive floor. Weights are indexed by the actual finite tests. -/
theorem registered_box_separate {I D : Type*}
    (f : D → (I → ℝ) → ℝ)
    (cv : ∀ t, ConvexOn ℝ (Set.Icc (0 : I → ℝ) 1) (f t))
    (T : Finset D) (ε : ℝ) (ep : 0 < ε)
    (bad : ∀ r ∈ Set.Icc (0 : I → ℝ) 1, ∃ t ∈ T, ε ≤ f t r) :
    ∃ w : ↥T → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ r ∈ Set.Icc (0 : I → ℝ) 1, ε ≤ ∑ i, w i * f i.val r := by
  classical
  let B := Set.Icc (0 : I → ℝ) 1
  let U := {z : ↥T → ℝ | ∀ i, z i < ε}
  let P := {z : ↥T → ℝ | ∃ r ∈ B, ∀ i : ↥T, f i.val r ≤ z i}
  have opened : IsOpen U := by
    have eq : U = ⋂ i : ↥T, {z : ↥T → ℝ | z i < ε} := by
      ext z
      simp only [U,Set.mem_setOf_eq,Set.mem_iInter]
    rw [eq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have uc : Convex ℝ U := by
    intro x hx y hy a b ha hb hab i
    exact (convex_Iio (𝕜:=ℝ) ε) (show x i ∈ Set.Iio ε from hx i)
      (show y i ∈ Set.Iio ε from hy i) ha hb hab
  have pc : Convex ℝ P := by
    rintro x ⟨r,hr,rx⟩ y ⟨s,hs,sy⟩ a b ha hb hab
    have box : Convex ℝ B := convex_Icc _ _
    refine ⟨a • r + b • s,box hr hs ha hb hab,?_⟩
    intro i
    refine ((cv i.val).2 hr hs ha hb hab).trans ?_
    change a * f i.val r + b * f i.val s ≤ a * x i + b * y i
    exact add_le_add (mul_le_mul_of_nonneg_left (rx i) ha) (mul_le_mul_of_nonneg_left (sy i) hb)
  have apart : Disjoint U P := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨r,hr,le⟩
    obtain ⟨t,ht,strict⟩ := bad r hr
    exact (not_lt_of_ge strict) ((le ⟨t,ht⟩).trans_lt (hz ⟨t,ht⟩))
  obtain ⟨φ,c,below,above⟩ := geometric_hahn_banach_open uc opened pc apart
  have cp : 0 < c := by
    simpa only [map_zero] using below 0 (fun _ => ep)
  let e := fun i j : ↥T => if i = j then (1:ℝ) else 0
  let w := fun i => φ (e i)
  have nn (i : ↥T) : 0 ≤ w i := by
    by_contra! hi
    let q := c / w i
    have qn : q < 0 := div_neg_of_pos_of_neg cp hi
    have inside : q • e i ∈ U := by
      intro j
      change q * e i j < ε
      by_cases same : i = j
      · rw [show e i j = 1 from if_pos same,mul_one]
        exact qn.trans ep
      rw [show e i j = 0 from if_neg same,mul_zero]
      exact ep
    have unjust := below _ inside
    rw [map_smul,smul_eq_mul] at unjust
    exact unjust.ne (div_mul_cancel₀ c hi.ne')
  have read (z : ↥T → ℝ) : φ z = ∑ i, w i * z i := by
    have split : (∑ i, z i • e i) = z := by
      funext j
      simp [Finset.sum_apply,e,mul_ite]
    calc
      φ z = φ (∑ i, z i • e i) := congrArg φ split.symm
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm] <;> rfl
  have cost (r) (hr : r ∈ B) : c ≤ ∑ i : ↥T, w i * f i.val r :=
    (above (fun i => f i.val r) ⟨r,hr,fun _ => le_rfl⟩).trans_eq (read _)
  let mass := ∑ i, w i
  have pos : 0 < mass := by
    by_contra! h
    have vanish (i) : w i = 0 := le_antisymm
      ((Finset.single_le_sum (s:=Finset.univ) (f:=w) (fun j _ => nn j) (Finset.mem_univ i)).trans h)
      (nn i)
    have wrong := cost 0 ⟨le_rfl,fun _ => zero_le_one⟩
    simp only [vanish,zero_mul,Finset.sum_const_zero] at wrong
    exact cp.not_ge wrong
  refine ⟨fun i => w i / mass,fun i => div_nonneg (nn i) pos.le,?_,?_⟩
  · rw [← Finset.sum_div]
    exact div_self pos.ne'
  intro r hr
  by_contra! poor
  have gap := below (fun _ => ∑ i, w i / mass * f i.val r) (fun _ => poor)
  rw [read,← Finset.sum_mul] at gap
  change mass * (∑ i, w i / mass * f i.val r) < c at gap
  simp only [div_mul_eq_mul_div,← Finset.sum_div] at gap
  rw [mul_comm mass,div_mul_cancel₀ _ pos.ne'] at gap
  exact gap.not_ge (cost r hr)

#print axioms registered_box_separate

/-- One set of at most dim + 1 physical measurements suffices both for
the pointwise failure and for a fixed weighted contradiction. -/
theorem registered_box_dual {I D : Type*} [Fintype I]
    (f : D → (I → ℝ) → ℝ) (cont : ∀ t, Continuous (f t))
    (cv : ∀ t, ConvexOn ℝ (Set.Icc (0 : I → ℝ) 1) (f t)) :
    (∃ r ∈ Set.Icc (0 : I → ℝ) 1, ∀ t, f t r ≤ 0) ∨
    ∃ (T : Finset D) (ε : ℝ), T.card ≤ Fintype.card I + 1 ∧ 0 < ε ∧
      (∀ r ∈ Set.Icc (0 : I → ℝ) 1, ∃ t ∈ T, ε < f t r) ∧
      ∃ w : ↥T → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ r ∈ Set.Icc (0 : I → ℝ) 1, ε < ∑ i, w i * f i.val r := by
  rcases registered_box_alternative f cont with solved | ⟨T,ε,ep,bad⟩
  · exact Or.inl solved
  obtain ⟨S,_,card,hit⟩ := registered_box_shrink f cv T ε bad
  have zero : (0 : I → ℝ) ∈ Set.Icc (0 : I → ℝ) 1 := ⟨le_rfl,fun _ => zero_le_one⟩
  obtain ⟨j,hj,_⟩ := hit 0 zero
  obtain ⟨α,hα,t,_,top,least⟩ := registered_box_finite_minimum (registered_box_compact I).isClosed
    Set.Subset.rfl ⟨0,zero⟩ f (fun i => (cont i).continuousOn) S ⟨j,hj⟩
  obtain ⟨s,hs,strict⟩ := hit α hα
  have room := strict.trans_le (top s hs)
  obtain ⟨w,nn,total,lower⟩ := registered_box_separate f cv S (f t α) (ep.trans room) least
  exact Or.inr ⟨S,ε,card,ep,hit,w,nn,total,fun r hr => room.trans_le (lower r hr)⟩

#print axioms registered_box_dual

/-- Both kinds of measured probes are convex. The weights of the old
aggregate may have either sign. The norm is taken after the full signed
sum and the actual observing derivative. -/
theorem registered_contract_probe_convex {I E V : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (frozen prim nextGrid : I → E → V) (u : I → ℝ) (t : Option (I × Bool))
    (z : E) (k : ℕ) (d fee : ℝ) (nn : 0 ≤ d)
    (sf : ∀ j, ContDiffAt ℝ k (frozen j) z)
    (sp : ∀ j, ContDiffAt ℝ k (prim j) z)
    (sn : ∀ j, ContDiffAt ℝ k (nextGrid j) z) :
    let residual := fun r : I → ℝ =>
      t.elim (fun x => ∑ j, u j • (prim j x - r j • nextGrid j x))
        fun p => frozen p.1 - r p.1 • nextGrid p.1
    ConvexOn ℝ (Set.Icc (0 : I → ℝ) 1)
      (fun r => d^k * ‖iteratedFDeriv ℝ k (residual r) z‖ - fee) := by
  intro residual
  have reg (r : I → ℝ) : ContDiffAt ℝ k (residual r) z := by
    dsimp only [residual]
    cases t with
    | none =>
      change ContDiffAt ℝ k (fun x => ∑ j, u j • (prim j x - r j • nextGrid j x)) z
      apply ContDiffAt.sum
      intro j _
      exact ((sp j).sub ((sn j).const_smul (r j))).const_smul (u j)
    | some p =>
      exact (sf p.1).sub ((sn p.1).const_smul (r p.1))
  have mix (r s : I → ℝ) (a b : ℝ) (hab : a+b = 1) :
      residual (a • r + b • s) = a • residual r + b • residual s := by
    have eq : b = 1-a := by linarith only [hab]
    subst b
    dsimp only [residual]
    funext x
    cases t with
    | none =>
      change (∑ j, u j • (prim j x - (a*r j+(1-a)*s j) • nextGrid j x)) =
        a • (∑ j, u j • (prim j x - r j • nextGrid j x)) +
          (1-a) • (∑ j, u j • (prim j x - s j • nextGrid j x))
      rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      module
    | some p =>
      change frozen p.1 x - (a*r p.1+(1-a)*s p.1) • nextGrid p.1 x =
        a • (frozen p.1 x - r p.1 • nextGrid p.1 x) +
          (1-a) • (frozen p.1 x - s p.1 • nextGrid p.1 x)
      module
  refine ⟨convex_Icc _ _,?_⟩
  intro r _ s _ a b ha hb hab
  change d^k * ‖iteratedFDeriv ℝ k (residual (a • r + b • s)) z‖ - fee ≤
    a * (d^k * ‖iteratedFDeriv ℝ k (residual r) z‖ - fee) +
    b * (d^k * ‖iteratedFDeriv ℝ k (residual s) z‖ - fee)
  rw [mix r s a b hab,iteratedFDeriv_add_apply ((reg r).const_smul a) ((reg s).const_smul b),
    iteratedFDeriv_const_smul_apply' (reg r),iteratedFDeriv_const_smul_apply' (reg s)]
  refine le_trans (sub_le_sub
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg nn k)) (le_refl fee)) ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  exact le_of_eq (by rw [show b = 1-a by linarith only [hab]]; ring)

#print axioms registered_contract_probe_convex

end RegisteredBoxDual

section RegisteredAngularContraction

set_option maxHeartbeats 58000000

/-- The density adjustment is made independently on each whole sheet,
before the equation for the gain is solved. These are density factors,
so their square roots act on both physical positions. -/
theorem registered_primary_two_factors {Θ : Type*} (G : GlobalSamplingPrimary Θ n M)
    (a b : ℝ) (ha : 0 ≤ a) :
    (G.reweight (fun _ => a)).reweight (fun _ => b) = G.reweight (fun _ => a*b) := by
  have re : (fun t => Real.sqrt b • Real.sqrt a • G.realPosition t) =
      fun t => Real.sqrt (a*b) • G.realPosition t := by
    funext t
    rw [smul_smul,Real.sqrt_mul ha,mul_comm]
  have im : (fun t => Real.sqrt b • Real.sqrt a • G.imagPosition t) =
      fun t => Real.sqrt (a*b) • G.imagPosition t := by
    funext t
    rw [smul_smul,Real.sqrt_mul ha,mul_comm]
  have pair {F H : GlobalSamplingPrimary Θ n M}
      (sameR : F.realPosition = H.realPosition) (sameI : F.imagPosition = H.imagPosition) :
      F = H := by
    cases F
    cases H
    cases sameR
    cases sameI
    rfl
  exact pair re im

#print axioms registered_primary_two_factors

theorem registered_contract_schedule {I : Type*} {r : I → ℝ}
    (hr : ∀ j, 0 ≤ r j) (cap : ∀ j, r j ≤ 1) (gain : I → ℝ) (upper : ∀ j, gain j ≤ 2) :
    ∀ j, r j * gain j ≤ 2 := by
  intro j
  calc
    _ ≤ r j * 2 := mul_le_mul_of_nonneg_left (upper j) (hr j)
    _ ≤ 2 := mul_le_of_le_one_left (by norm_num) (cap j)

#print axioms registered_contract_schedule

/-- All derivatives in the observing variable are taken before the price
is evaluated as a continuous function of the finite list of densities. -/
theorem registered_contract_jet {I V : Type*} [Fintype I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F H : I → X → V)
    (u : I → ℝ) (z : X) (k : ℕ)
    (sf : ∀ i, ContDiffAt ℝ k (F i) z)
    (sh : ∀ i, ContDiffAt ℝ k (H i) z) :
    Continuous (fun r : I → ℝ => iteratedFDeriv ℝ k
      (fun x => ∑ i, u i • (F i x - r i • H i x)) z) := by
  have expand (r : I → ℝ) :
      iteratedFDeriv ℝ k (fun x => ∑ i, u i • (F i x - r i • H i x)) z =
      ∑ i, u i • (iteratedFDeriv ℝ k (F i) z - r i • iteratedFDeriv ℝ k (H i) z) := by
    let g := fun i => u i • (F i - r i • H i)
    have diff (i : I) : ContDiffAt ℝ k (F i - r i • H i) z :=
      (sf i).sub ((sh i).const_smul _)
    have reg (i : I) (_ : i ∈ (Finset.univ : Finset I)) :
        ContDiffAt ℝ k (g i) z := (diff i).const_smul _
    change iteratedFDeriv ℝ k (fun x => ∑ i, g i x) z = _
    rw [iteratedFDeriv_fun_sum_apply reg]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [g]
    rw [iteratedFDeriv_const_smul_apply' (diff i),
      iteratedFDeriv_sub_apply (sf i) ((sh i).const_smul (r i)),
      iteratedFDeriv_const_smul_apply' (sh i)]
  simp_rw [expand]
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.smul (continuous_const.sub ((continuous_apply i).smul continuous_const))

#print axioms registered_contract_jet

theorem registered_contract_entry {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F H : X → V) (i : I) (z : X) (k : ℕ)
    (sf : ContDiffAt ℝ k F z) (sh : ContDiffAt ℝ k H z) :
    Continuous (fun r : I → ℝ => iteratedFDeriv ℝ k (F - r i • H) z) := by
  have expand (r : I → ℝ) : iteratedFDeriv ℝ k (F - r i • H) z =
      iteratedFDeriv ℝ k F z - r i • iteratedFDeriv ℝ k H z := by
    rw [iteratedFDeriv_sub_apply sf (sh.const_smul (r i)),iteratedFDeriv_const_smul_apply' sh]
  simp_rw [expand]
  exact continuous_const.sub ((continuous_apply i).smul continuous_const)

#print axioms registered_contract_entry

theorem registered_contract_limit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (O : Set X) (d : Pos) (m : ℕ) (a : ℝ)
    (nn : 0 ≤ a)
    (paid : ∀ k ≤ m, ∀ z ∈ O, (d:ℝ)^k * ‖iteratedFDeriv ℝ k f z‖ - a ≤ 0) :
    registeredWindowCost m d O f ≤ a := by
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  intro c hc
  rcases hc with rfl | ⟨k,hk,z,hz,rfl⟩
  · exact nn
  exact sub_nonpos.mp (paid k hk z hz)

#print axioms registered_contract_limit

theorem registered_contract_exterior {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (U V : GlobalSamplingPrimary Θ n M) (r : ℝ) (hr : 0 ≤ r)
    (Z : Set M) (closed : IsClosed Z)
    (live : ∀ j, tsupport ((Q.positions V).realPosition j) ∪
      tsupport ((Q.positions V).imagPosition j) ⊆ Z)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (off : e.symm z ∉ Z)
    (eq : (Q.diagonal U e - Q.diagonal V e) z = 0) :
    (Q.diagonal U e - Q.diagonal (V.reweight (fun _ => r)) e) z = 0 := by
  let P := Q.positions V
  have support : ∀ j, tsupport (P.realPosition j) ⊆ Z ∧ tsupport (P.imagPosition j) ⊆ Z :=
    fun j => ⟨subset_union_left.trans (live j),subset_union_right.trans (live j)⟩
  have germ := P.chartMean_eventually_zero_off e he Z closed support hz off
  have dead : Q.diagonal V e z = 0 :=
    Finset.sum_eq_zero (fun j _ => germ.self_of_nhds j)
  rw [Pi.sub_apply,Q.registered_gain V r hr,dead,smul_zero]
  simpa only [Pi.sub_apply,dead] using eq

#print axioms registered_contract_exterior


abbrev ReachedGaussianPartition.RegisteredAngularOutcome
    [DecidableEq L] {codim : ℕ}
    {Idx F₀ : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F₀)
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (u : E₀.registeredSheetIndex R step → ℝ) (N : ℕ)
    (signal : ℕ → ℝ) (value right mass entry total : ℝ) (grade : ℕ)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (phase : JointLetter → M → ℝ) (wave : JointLetter → ℝ)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M) : Prop :=
    let x := blockExponent stage+2*par.β
    let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
    let v : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let last := N+q+5
    let width : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := (width:ℝ)
    let a := d^2
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
    let seed := fun (U V : Family) => fun j : I₀ => E₀.registeredNormalizedColumn R width (atoms j.1 j.2)
      (U j.1 j.2) (V j.1 j.2)
    let Hⱼ := fun U V j => (seed U V j).registeredSignedStage R E₀ order
    let density := fun U V j m (i : I₀) => (Hⱼ U V j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun U V i j => a * registeredSignedResponse q d (density U V) i j
    let h₁ := site.amplitude
    let η := h₁^(blockExponent stage/2)
    let τ := h₁^par.β
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let F := fun k => registeredGaugeNodePrice k τ (signal (k+1)) value right
    let unitPrice := fun k => registeredGaugeNodePrice k 1 (signal (k+1)) value right
    let column := fun k => ‖integerFeedbackStressRead tensor‖ * (mass *
      (mass * |entry| * unitPrice k * registeredNodeObserverPrice site k))
    let wide := ((v:ℝ)/d)^last
    let factor := 8*η*wide*column last
    let target := if factor = 0 then (1/2:ℝ) else min (1/2) (column q/factor)
    let installed := site.withMaterialPhases phase wave
    let revised := fun gain : I₀ → ℝ => fun i l => (nextGrid i l).reweight (fun _ => gain ⟨i,l⟩)
    let selected := fun gain : I₀ → ℝ =>
      (⟨originalSiteLatticeWeight atoms (revised gain) (fun _ => a),sampledPrimaryLabel⟩ : JointWeight)
    let data := fun W : JointWeight =>
      (∃ P : PrimaryFeedbackComponents installed grade 1 1, P.selected = W ∧
        ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable installed P.selected o).phase) ∧
      ∀ j : Fin 3,
        let k := quarticFeedbackSourceOrder grade (nativeGridFeedbackDepth n stage) j
        ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
        let edge : Pos := ⟨Real.sqrt (h₁^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ∀ o : L, ∀ z ∈ site.obs o,
          installed.observedVelocityWindow W o k edge cost.primary (par.β+par.η) 0 z
    let read := fun (G : Family) (i : ↥E₀.labels) (j : I₀) (z : X) =>
      integerFeedbackStressRead (E₀.equation R i).stress
        ((atoms j.1 j.2).diagonal (G j.1 j.2) (site.chart (owner i.val)) z)
    let Label := Option (I₀ × Bool)
    let highest : Label → ℕ := fun tag => Option.elim tag last fun t => if t.2 then last else q
    let lower := fun b : Bool => if b then last else q
    let first := a*(τ^(last+q)*min (1/2) (column q/(1+8*η*column last)))
    let bound : Label → ℝ := fun t => Option.elim t first fun p => a*(column (lower p.2)/τ^2)
    let residual := fun (r : I₀ → ℝ) (t : Label) (i : ↥E₀.labels) =>
      Option.elim t (fun z => ∑ j, u j • (read prim i j z - r j • read nextGrid i j z))
        fun p => read frozen i p.1 - r p.1 • read nextGrid i p.1
    let Probe := Σ t : Label, Σ i : ↥E₀.labels, Fin (highest t+1) × ↥(O i)
    let excess := fun (p : Probe) (r : I₀ → ℝ) =>
      let k := p.2.2.1.val
      d^k * ‖iteratedFDeriv ℝ k (residual r p.1 p.2.1) p.2.2.2.val‖ - bound p.1
    let density := fun r : I₀ → ℝ => fun i l => (nextGrid i l).reweight (fun _ => r ⟨i,l⟩)
    (∃ (r gain : I₀ → ℝ), r ∈ Set.Icc 0 1 ∧
      (∀ i, 0 < gain i) ∧ (∀ i, gain i ≤ 2) ∧ (∀ i, |gain i-1| ≤ η/(1-η)) ∧
      (∀ i, gain i*B i = B i - ∑ j, gain j*response frozen (density r) i j) ∧
      (∀ p, excess p r ≤ 0) ∧
      let W := selected (fun j => r j * gain j)
      data W ∧
      Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site phase wave stage grade rates
        (registeredFirstMeanShare cost 2) W W W (0:Fin 2).castSucc) ∧
      ∀ V Z : JointWeight, Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site phase wave
        stage grade rates cost W V Z (0:Fin 2).castSucc)) ∨
    ∃ (T : Finset Probe) (ε : ℝ), T.card ≤ Fintype.card I₀+1 ∧ 0 < ε ∧
      (∀ r ∈ Set.Icc (0 : I₀ → ℝ) 1, ∃ p ∈ T, ε < excess p r) ∧
      ∃ w : ↥T → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ r ∈ Set.Icc (0 : I₀ → ℝ) 1, ε < ∑ i, w i * excess i.val r

theorem ReachedGaussianPartition.registered_angular_tests
    [DecidableEq L] {codim : ℕ}
    {Idx F₀ : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F₀)
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (u : E₀.registeredSheetIndex R step → ℝ) (N : ℕ)
    (signal : ℕ → ℝ) (value right mass entry total : ℝ) (grade : ℕ)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (phase : JointLetter → M → ℝ) (wave : JointLetter → ℝ) :
    let x := blockExponent stage+2*par.β
    let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
    let v : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let last := N+q+5
    E₀.RegisteredReplacementWindow R order step atoms prim p q C par band
      (site.amplitude^(blockExponent stage/2)) u →
    E₀.RegisteredPaidShiftWindow R order step atoms prim p q C par band u last v
      signal value right mass entry total →
    E₀.RegisteredRenewedFirst (codim:=codim) R dual basis order step atoms p q N C par total grade rates cost →
    let width : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := (width:ℝ)
    let a := d^2
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
    let seed := fun (U V : Family) => fun j : I₀ => E₀.registeredNormalizedColumn R width (atoms j.1 j.2)
      (U j.1 j.2) (V j.1 j.2)
    let Hⱼ := fun U V j => (seed U V j).registeredSignedStage R E₀ order
    let density := fun U V j m (i : I₀) => (Hⱼ U V j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun U V i j => a * registeredSignedResponse q d (density U V) i j
    let h₁ := site.amplitude
    let η := h₁^(blockExponent stage/2)
    let τ := h₁^par.β
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let F := fun k => registeredGaugeNodePrice k τ (signal (k+1)) value right
    let unitPrice := fun k => registeredGaugeNodePrice k 1 (signal (k+1)) value right
    let column := fun k => ‖integerFeedbackStressRead tensor‖ * (mass *
      (mass * |entry| * unitPrice k * registeredNodeObserverPrice site k))
    let wide := ((v:ℝ)/d)^last
    let factor := 8*η*wide*column last
    let target := if factor = 0 then (1/2:ℝ) else min (1/2) (column q/factor)
    ∀ nextGrid : Family,
    let installed := site.withMaterialPhases phase wave
    let revised := fun gain : I₀ → ℝ => fun i l => (nextGrid i l).reweight (fun _ => gain ⟨i,l⟩)
    let selected := fun gain : I₀ → ℝ =>
      (⟨originalSiteLatticeWeight atoms (revised gain) (fun _ => a),sampledPrimaryLabel⟩ : JointWeight)
    let data := fun W : JointWeight =>
      (∃ P : PrimaryFeedbackComponents installed grade 1 1, P.selected = W ∧
        ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable installed P.selected o).phase) ∧
      ∀ j : Fin 3,
        let k := quarticFeedbackSourceOrder grade (nativeGridFeedbackDepth n stage) j
        ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
        let edge : Pos := ⟨Real.sqrt (h₁^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ∀ o : L, ∀ z ∈ site.obs o,
          installed.observedVelocityWindow W o k edge cost.primary (par.β+par.η) 0 z
    (∀ gain : I₀ → ℝ, (∀ i, gain i ≤ 2) → data (selected gain)) →
    let A := fun j : I₀ => (atoms j.1 j.2).positions (nextGrid j.1 j.2)
    let Live := fun j => {b | E₀.registeredFeedbackLive R step width par.β b j} ∪
      ⋃ l, (tsupport ((A j).realPosition l) ∪ tsupport ((A j).imagPosition l))
    (∀ j, IsClosed (Live j)) →
    (∀ j o z, z ∈ (site.chart o).target → (site.chart o).symm z ∉ Live j →
      ((atoms j.1 j.2).diagonal (frozen j.1 j.2) (site.chart o) -
        (atoms j.1 j.2).diagonal (nextGrid j.1 j.2) (site.chart o)) z = 0) →
    (∀ size : ℕ, (∀ i : ↥E₀.labels, (R i.val).packet.count ≤ size) →
      ∀ b : M, ((Finset.univ.filter (fun j => b ∈ Live j)).card:ℝ) ≤
        (registeredReturnCount n M L size:ℝ)*(9^n*site.amplitude^(-(blockExponent stage/1024)))) →
    let read := fun (G : Family) (i : ↥E₀.labels) (j : I₀) (z : X) =>
      integerFeedbackStressRead (E₀.equation R i).stress
        ((atoms j.1 j.2).diagonal (G j.1 j.2) (site.chart (owner i.val)) z)
    let Label := Option (I₀ × Bool)
    let highest : Label → ℕ := fun tag => Option.elim tag last fun t => if t.2 then last else q
    let lower := fun b : Bool => if b then last else q
    let first := a*(τ^(last+q)*min (1/2) (column q/(1+8*η*column last)))
    let bound : Label → ℝ := fun t => Option.elim t first fun p => a*(column (lower p.2)/τ^2)
    let residual := fun (r : I₀ → ℝ) (t : Label) (i : ↥E₀.labels) =>
      Option.elim t (fun z => ∑ j, u j • (read prim i j z - r j • read nextGrid i j z))
        fun p => read frozen i p.1 - r p.1 • read nextGrid i p.1
    let Probe := Σ t : Label, Σ i : ↥E₀.labels, Fin (highest t+1) × ↥(O i)
    let excess := fun (p : Probe) (r : I₀ → ℝ) =>
      let k := p.2.2.1.val
      d^k * ‖iteratedFDeriv ℝ k (residual r p.1 p.2.1) p.2.2.2.val‖ - bound p.1
    let density := fun r : I₀ → ℝ => fun i l => (nextGrid i l).reweight (fun _ => r ⟨i,l⟩)
    (∃ (r gain : I₀ → ℝ), r ∈ Set.Icc 0 1 ∧
      (∀ i, 0 < gain i) ∧ (∀ i, gain i ≤ 2) ∧ (∀ i, |gain i-1| ≤ η/(1-η)) ∧
      (∀ i, gain i*B i = B i - ∑ j, gain j*response frozen (density r) i j) ∧
      (∀ p, excess p r ≤ 0) ∧
      let W := selected (fun j => r j * gain j)
      data W ∧
      Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site phase wave stage grade rates
        (registeredFirstMeanShare cost 2) W W W (0:Fin 2).castSucc) ∧
      ∀ V Z : JointWeight, Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site phase wave
        stage grade rates cost W V Z (0:Fin 2).castSucc)) ∨
    ∃ (T : Finset Probe) (ε : ℝ), T.card ≤ Fintype.card I₀+1 ∧ 0 < ε ∧
      (∀ r ∈ Set.Icc (0 : I₀ → ℝ) 1, ∃ p ∈ T, ε < excess p r) ∧
      ∃ w : ↥T → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ r ∈ Set.Icc (0 : I₀ → ℝ) 1, ε < ∑ i, w i * excess i.val r := by
  classical
  intro x band v last window shift renew width d a frozen I₀ loc c B Family seed Hⱼ density₀
    response h₁ η τ O F unitPrice column wide factor target nextGrid installed revised selected data
    lattice A Live closed outside counted read Label highest lower first bound residual Probe excess density
  have regular (G : Family) (i : ↥E₀.labels) (j : I₀) (z : X) (hz : z ∈ O i) (k : ℕ) :
      ContDiffAt ℝ k (read G i j) z := by
    let o := owner i.val
    let ob := site.chart o
    have hit : z ∈ ob.target := (E₀.equation R i).inside hz
    have atlas : ob ∈ IsManifold.maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
    have paid := ((atoms j.1 j.2).diagonal_smooth (G j.1 j.2) ob atlas).contDiffAt
      (ob.open_target.mem_nhds hit)
    exact ((integerFeedbackStressRead (E₀.equation R i).stress).contDiff.contDiffAt.comp z
      paid).of_le (by simp)
  have continuous (p : Probe) : Continuous (excess p) := by
    rcases p with ⟨t,i,k,z⟩
    have ok : Continuous (fun r => iteratedFDeriv ℝ k.val (residual r t i) z.val) := by
      cases t with
      | none =>
        exact registered_contract_jet (read prim i) (read nextGrid i) u z.val k.val
          (fun j => regular prim i j _ z.property _) (fun j => regular nextGrid i j _ z.property _)
      | some p =>
        exact registered_contract_entry (read frozen i p.1) (read nextGrid i p.1) p.1 z.val k.val
          (regular frozen i p.1 _ z.property _) (regular nextGrid i p.1 _ z.property _)
    exact (continuous_const.mul ok.norm).sub continuous_const
  have cv (p : Probe) : ConvexOn ℝ (Set.Icc (0 : I₀ → ℝ) 1) (excess p) := by
    rcases p with ⟨t,i,k,z⟩
    exact registered_contract_probe_convex (read frozen i) (read prim i) (read nextGrid i) u t
      z.val k.val d (bound t) width.property.le
      (fun j => regular frozen i j _ z.property _) (fun j => regular prim i j _ z.property _)
      (fun j => regular nextGrid i j _ z.property _)
  rcases registered_box_dual excess continuous cv with ⟨r,good,paid⟩ | fail
  · left
    have tp : 0 < τ := Real.rpow_pos_of_pos site.positive _
    have ep : 0 < η := Real.rpow_pos_of_pos site.positive _
    have an : 0 ≤ a := sq_nonneg _
    have cn (k : ℕ) : 0 ≤ column k := by
      apply mul_nonneg (norm_nonneg _)
      rw [show mass * (mass * |entry| * unitPrice k * registeredNodeObserverPrice site k) =
        (mass*mass) * (|entry| * unitPrice k * registeredNodeObserverPrice site k) by ring]
      exact mul_nonneg (mul_self_nonneg mass)
        (mul_nonneg (mul_nonneg (abs_nonneg _) (registeredGaugeNodePrice_nonneg _ _ _ _ _))
          (registered_node_observer_nonneg site k))
    have limits (t : Label) : 0 ≤ bound t := by
      cases t with
      | none =>
        have dn : 0 ≤ 1+8*η*column last :=
          add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) ep.le) (cn _))
        exact mul_nonneg an (mul_nonneg (pow_nonneg tp.le _)
          (le_min (by norm_num) (div_nonneg (cn _) dn)))
      | some p => exact mul_nonneg an (div_nonneg (cn _) (sq_nonneg _))
    have priced (t : Label) (i : ↥E₀.labels) :
        registeredWindowCost (highest t) width (O i) (residual r t i) ≤ bound t := by
      apply registered_contract_limit _ _ _ _ _ (limits t)
      intro k hk z hz
      exact paid ⟨t,i,⟨k,Nat.lt_succ_of_le hk⟩,⟨z,hz⟩⟩
    have measured (flag : Bool) :
        E₀.RegisteredMeasuredColumnsOn R order step width par.β atoms frozen (density r) Live
          (lower flag) (column (lower flag)) := by
      intro τ₀ j Q D
      constructor
      · intro o z hz out
        have atlas := nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
        exact registered_contract_exterior Q (frozen j.1 j.2) (nextGrid j.1 j.2) (r j)
          (good.1 j) (Live j) (closed j) (fun l => (subset_iUnion
            (fun k => tsupport ((A j).realPosition k) ∪ tsupport ((A j).imagPosition k)) l).trans
              subset_union_right) _ atlas z hz out (outside j o z hz out)
      intro i
      have eq : (fun z => integerFeedbackStressRead (E₀.equation R i).stress (D (owner i.val) z)) =
          residual r (some (j,flag)) i := by
        funext z
        let e := site.chart (owner i.val)
        change integerFeedbackStressRead (E₀.equation R i).stress
          (Q.diagonal (frozen j.1 j.2) e z -
            Q.diagonal ((nextGrid j.1 j.2).reweight (fun _ => r j)) e z) =
          read frozen i j z - r j • read nextGrid i j z
        rw [Q.registered_gain _ _ (good.1 j),map_sub,map_smul] <;> rfl
      rw [eq]
      exact priced (some (j,flag)) i
    have small (i : ↥E₀.labels) :
        registeredWindowCost last width (O i) (E₀.registeredShiftRead R order step atoms prim
          (density r) u i) ≤ first := by
      have eq : E₀.registeredShiftRead R order step atoms prim (density r) u i =
          residual r none i := by
        funext z
        let e := site.chart (owner i.val)
        let J := integerFeedbackStressRead (E₀.equation R i).stress
        change J (∑ j : I₀, u j • ((atoms j.1 j.2).diagonal (prim j.1 j.2) e z -
          (atoms j.1 j.2).diagonal ((nextGrid j.1 j.2).reweight (fun _ => r j)) e z)) =
            ∑ j : I₀, u j • (read prim i j z - r j • read nextGrid i j z)
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul,map_sub,(atoms j.1 j.2).registered_gain _ _ (good.1 j),map_smul] <;> rfl
      rw [eq]
      exact priced none i
    let scaled := fun gain : I₀ → ℝ => fun i l =>
      ((density r) i l).reweight (fun _ => gain ⟨i,l⟩)
    let chosen := fun gain : I₀ → ℝ =>
      (⟨originalSiteLatticeWeight atoms (scaled gain) (fun _ => a),sampledPrimaryLabel⟩ : JointWeight)
    have coincide (gain : I₀ → ℝ) : chosen gain = selected (fun j => r j * gain j) := by
      have eq : scaled gain = revised (fun j => r j * gain j) := by
        funext i l
        exact registered_primary_two_factors (nextGrid i l) _ _ (good.1 ⟨i,l⟩)
      change (⟨originalSiteLatticeWeight atoms (scaled gain) (fun _ => a),sampledPrimaryLabel⟩ :
        JointWeight) = _
      rw [eq] <;> rfl
    have tables (gain : I₀ → ℝ) (high : ∀ i, gain i ≤ 2) : data (chosen gain) := by
      rw [coincide]
      exact lattice _ (registered_contract_schedule (r:=r) good.1 good.2 gain high)
    have fit : q ≤ last := by dsimp only [last]; omega
    obtain ⟨gain,pos,upper,close,balance,all⟩ :=
      E₀.registered_first_angular_purchase (codim:=codim) R dual basis order step atoms prim
        p q C par u N signal value right mass entry total grade rates cost phase wave window shift
        renew (density r) (Or.inr (Or.inr ⟨Live,closed,counted,measured false,measured true⟩))
        (Or.inr ⟨fit,small⟩) tables
    refine ⟨r,gain,good,pos,upper,close,balance,paid,?_⟩
    rw [← coincide gain]
    exact all
  exact Or.inr fail

#print axioms ReachedGaussianPartition.registered_angular_tests

end RegisteredAngularContraction

end RegisteredJointCharges
end ActualPaidPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
