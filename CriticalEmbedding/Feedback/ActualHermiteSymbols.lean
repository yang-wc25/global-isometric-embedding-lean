import CriticalEmbedding.Feedback.ActualVisitComparison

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

open GlobalEmbedding.Upgrade GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Metric Installation.NativeAccelerationJets GlobalEmbedding.Paper.SymmetricSquareNorms
set_option maxHeartbeats 50000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 31000
variable [DecidableEq L]

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)

section RegisteredLeadingSlot
open Endpoint.PrimaryGaussianTransport IsManifold GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 28000
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)

variable {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀]
    [FiniteDimensional ℝ S₀] {k₀ : ℕ}

def registeredSymbolCut (δ : ℝ) (b : Fin 2 → StrongDual ℝ X) (c s : X → ℝ) (y : X) : X :=
  let sharp := (InnerProductSpace.toDual ℝ X).symm
  δ • (s y • sharp (b 0) + c y • sharp (b 1))

def registeredSymbolFast (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X)
    (b : Fin 2 → StrongDual ℝ X) (c s : X → ℝ) (y : X) : StrongDual ℝ S₀ :=
  c y • mixedStressCovector j ξ (b 0) - s y • mixedStressCovector j ξ (b 1)

/-- Only the two slow carrier derivatives and the two connection terms remain. -/
def registeredSymbolSlow (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y₀)
    (δ : ℝ) (ξ : StrongDual ℝ X) (b : Fin 2 → StrongDual ℝ X)
    (c s : X → ℝ) (y : X) : StrongDual ℝ S₀ :=
  let sharp := (InnerProductSpace.toDual ℝ X).symm
  δ • (s y • homogeneousStress j G (fun _ => sharp (b 0)) y +
    c y • homogeneousStress j G (fun _ => sharp (b 1)) y) +
  mixedStressCovector j (δ • fderiv ℝ s y - c y • ξ) (b 0) +
  mixedStressCovector j (δ • fderiv ℝ c y + s y • ξ) (b 1)

theorem registered_symbol_stress (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (G : X → Y₀) (δ : ℝ) (ξ : StrongDual ℝ X) (b : Fin 2 → StrongDual ℝ X)
    (c s : X → ℝ) (y : X) (dc : DifferentiableAt ℝ c y) (ds : DifferentiableAt ℝ s y) :
    homogeneousStress j G (registeredSymbolCut δ b c s) y =
      registeredSymbolFast j ξ b c s y + registeredSymbolSlow j G δ ξ b c s y := by
  let sharp := (InnerProductSpace.toDual ℝ X).symm
  have left : DifferentiableAt ℝ (fun t => s t • sharp (b 0)) y :=
    ds.smul (differentiableAt_const _)
  have right : DifferentiableAt ℝ (fun t => c t • sharp (b 1)) y :=
    dc.smul (differentiableAt_const _)
  change homogeneousStress j G
    (fun t => δ • (s t • sharp (b 0) + c t • sharp (b 1))) y = _
  rw [homogeneousStress_constant_multiple j G δ
      (fun t => s t • sharp (b 0) + c t • sharp (b 1)) y (left.add right),
    homogeneousStress_add j G (fun t => s t • sharp (b 0))
      (fun t => c t • sharp (b 1)) left right,
    homogeneousStress_cutoff j G s (fun _ => sharp (b 0)) ds (differentiableAt_const _),
    homogeneousStress_cutoff j G c (fun _ => sharp (b 1)) dc (differentiableAt_const _),
    cutoffStress_eq_mixed,cutoffStress_eq_mixed]
  apply ContinuousLinearMap.ext
  intro q
  simp only [registeredSymbolSlow,registeredSymbolFast,sharp,LinearIsometryEquiv.apply_symm_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    mixedStressCovector_apply,smul_eq_mul]
  ring

#print axioms registered_symbol_stress

variable {F₀ : M → Y₀} {e₀ : OpenPartialHomeomorph M X} {σ₀ : ℝ}
    (N₀ : NormalMeanChart S₀ k₀ F₀ e₀ σ₀)

/-- At every observation point the inverse uses the metric at the
original center, as in RegisteredFineVisits. -/
def registeredSymbolLift (z y : X) : StrongDual ℝ S₀ →ₗ[ℝ] Y₀ :=
  let G := F₀ ∘ (e₀.symm : X → M)
  let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k₀)
  let row := physicalMaterialShapeRow N₀.stress σ₀ G N₀.frame str y
  let sharp := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E k₀)).symm
  { toFun := fun L => N₀.frame y (sharp (metricRowCoefficient (N₀.metric z) row L))
    map_add' := by
      intro u v
      simp only [metricRowCoefficient,ContinuousLinearMap.add_comp,map_add]
    map_smul' := by
      intro r u
      simp only [metricRowCoefficient,ContinuousLinearMap.smul_comp,map_smul,RingHom.id_apply] }

theorem registered_symbol_ground (z : X) (hz : z ∈ N₀.domain)
    (reg : ContDiffAt ℝ ∞ (F₀ ∘ (e₀.symm : X → M)) z)
    (ξ : StrongDual ℝ X) (b : Fin 2 → StrongDual ℝ X)
    (c s : X → ℝ) (y : X) :
    registeredSymbolLift N₀ z z (registeredSymbolFast N₀.stress ξ b c s y) =
      c y • N₀.groundVector z ξ (b 0) - s y • N₀.groundVector z ξ (b 1) := by
  unfold registeredSymbolFast
  rw [map_sub,map_smul,map_smul]
  unfold NormalMeanChart.groundVector
  rw [normalChart_physical_shape N₀ z hz reg] <;> rfl

#print axioms registered_symbol_ground

/-- The entire signed discrepancy at a single observer. The first
term is tangential. The second records the motion of the normal lift.
The last term contains the differentiated remainder, cutoff and slow
derivatives of the leading covector. -/
def registeredSlotTail (z : X) (δ : ℝ) (ξ : StrongDual ℝ X)
    (b : Fin 2 → StrongDual ℝ X) (c s χ : X → ℝ) (cut : X → X) (y : X) : Y₀ :=
  let G := F₀ ∘ (e₀.symm : X → M)
  let j := N₀.stress
  let low := registeredSymbolCut δ b c s
  let fast := registeredSymbolFast j ξ b c s y
  let slow := registeredSymbolSlow j G δ ξ b c s y
  let extra := fun x => cut x - χ x • low x
  let L := registeredSymbolLift N₀ z
  freeGramRightInverse (fderiv ℝ G y) (σ₀ • cut y) +
    χ y • (L y fast - L z fast) +
    L y (homogeneousStress j G extra y + cutoffStress j χ low y + χ y • slow)

theorem registered_single_symbol (z : X) (δ : ℝ) (ξ : StrongDual ℝ X)
    (b : Fin 2 → StrongDual ℝ X) (c s χ : X → ℝ) (cut : X → X) (y : X)
    (dc : DifferentiableAt ℝ c y) (ds : DifferentiableAt ℝ s y)
    (dχ : DifferentiableAt ℝ χ y) (dcut : DifferentiableAt ℝ cut y) :
    let G := F₀ ∘ (e₀.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k₀)
    registeredSlotVector N₀.stress (N₀.metric z) σ₀ G N₀.frame str cut 0 y =
      χ y • registeredSymbolLift N₀ z z (registeredSymbolFast N₀.stress ξ b c s y) +
      registeredSlotTail N₀ z δ ξ b c s χ cut y := by
  intro G str
  let j := N₀.stress
  let low := registeredSymbolCut δ b c s
  let extra := fun x => cut x - χ x • low x
  let L := registeredSymbolLift N₀ z
  let sharp := (InnerProductSpace.toDual ℝ X).symm
  have dl : DifferentiableAt ℝ low y :=
    ((ds.smul (differentiableAt_const (sharp (b 0)))).add
      (dc.smul (differentiableAt_const (sharp (b 1))))).const_smul δ
  have dp : DifferentiableAt ℝ (fun x => χ x • low x) y := dχ.smul dl
  have de : DifferentiableAt ℝ extra y := dcut.sub dp
  have total : homogeneousStress j G cut y =
      homogeneousStress j G extra y + χ y •
        (registeredSymbolFast j ξ b c s y + registeredSymbolSlow j G δ ξ b c s y) +
        cutoffStress j χ low y := by
    have parts := homogeneousStress_add j G extra (fun x => χ x • low x) de dp
    have eq : (fun x => extra x + χ x • low x) = cut := by
      funext x
      exact sub_add_cancel _ _
    rw [eq,homogeneousStress_cutoff j G χ low dχ dl] at parts
    have first : homogeneousStress j G low y =
        registeredSymbolFast j ξ b c s y + registeredSymbolSlow j G δ ξ b c s y :=
      registered_symbol_stress j G δ ξ b c s y dc ds
    rw [parts,← add_assoc,first]
  simp only [registeredSlotVector,Pi.zero_apply,smul_zero,sub_zero,ContinuousLinearMap.id_apply]
  change freeGramRightInverse (fderiv ℝ G y) (σ₀ • cut y) +
    L y (homogeneousStress j G cut y) = _
  rw [total]
  simp only [registeredSlotTail,smul_add,map_add,map_smul,smul_sub]
  dsimp only [L,extra,low,G,j]
  abel

#print axioms registered_single_symbol
end RegisteredLeadingSlot

section RegisteredFirstDrawPosition

open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 63000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 29000

local notation "Y₀" => CriticalEmbedding.E (criticalDim n)

/-- The actual first representative of a visit. The position in each
quadrature is its signed fast symbol plus the explicit tail. At every
point the input to the complementary stress is exactly the selected
complement multiplied by the square of the actual draw width. -/
theorem registered_first_draw_position
    {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    {k₀ : ℕ} {F₀ : M → Y₀} {e₀ : OpenPartialHomeomorph M X} {σ₀ : ℝ}
    (N₀ : NormalMeanChart S₀ k₀ F₀ e₀ σ₀)
    {m : PolynomialMark (Fin 1) n (criticalDim n)}
    {ξ : StrongDual ℝ X} {z : X} {w : Pos} {gate : X → ℝ}
    {β : Fin 2 → StrongDual ℝ X} {A : SchwartzMap X ℂ}
    {a b : SchwartzMap X (StrongDual ℝ X)}
    (draw : RegisteredFineDraw m ξ z w gate β A a b)
    (χ : X → ℝ) (Ω : Set X) (U V : M → Y₀) :
    let d₀ := registeredPrimaryWidth w
    let φ := fun _ : Unit => fun x => ξ (x-z)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let cov := ordinaryReturnCovectors z d₀ β carrier A 0 a b
    let sharp := (InnerProductSpace.toDual ℝ X).symm
    let c := registeredGroundCarrier m (fun _ => 1) 0 w z false
    let s := registeredGroundCarrier m (fun _ => 1) 0 w z true
    let y := GaussianPrimary.offset z d₀
    let p := fun x => (carrier x).re • a (y x) - (carrier x).im • b (y x)
    let q := fun x => (carrier x).re • b (y x) + (carrier x).im • a (y x)
    let J := fun x => χ x • (cov x).1
    let K := fun x => χ x • (cov x).2
    let G := F₀ ∘ (e₀.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k₀)
    let δ := (w:ℝ)^2
    let P := fun r t x => registeredSymbolLift N₀ z z (registeredSymbolFast N₀.stress ξ β r t x)
    let T := registeredSlotTail N₀ z δ ξ β
    RegisteredSlotRepresentatives N₀.stress (N₀.metric z) σ₀ G N₀.frame str e₀ Ω χ
      cov carrier 0 0 U V →
    (∀ x, J x - χ x • registeredSymbolCut δ β c s x = χ x • ((d₀:ℝ)^2 • sharp (p x))) ∧
    (∀ x, K x - χ x • registeredSymbolCut δ β s (-c) x = χ x • ((d₀:ℝ)^2 • sharp (q x))) ∧
    ∀ x ∈ Ω, DifferentiableAt ℝ χ x →
      U (e₀.symm x) = χ x • P c s x + T c s χ J x ∧
      V (e₀.symm x) = χ x • P s (-c) x + T s (-c) χ K x := by
  intro d₀ φ wave carrier cov sharp c s y p q J K G str δ P T fields
  have unit : gate 0 = 1 := by
    have h : (w:ℝ)^2 * gate 0 = (w:ℝ)^2 := by
      simpa [registeredGroundCarrier,GaussianPrimary.offset] using (draw.2 0).1
    exact mul_left_cancel₀ (pow_ne_zero 2 w.property.ne') (h.trans (mul_one _).symm)
  have eq (side : Bool) : registeredGroundCarrier m gate 0 w z side =
      registeredGroundCarrier m (fun _ => 1) 0 w z side := by
    funext x
    simp only [registeredGroundCarrier,zero_smul,unit]
  have split (x : X) :
      (cov x).1 = registeredSymbolCut δ β c s x + (d₀:ℝ)^2 • sharp (p x) ∧
      (cov x).2 = registeredSymbolCut δ β s (-c) x + (d₀:ℝ)^2 • sharp (q x) := by
    have pair := ((draw.2 0).2.2.2.2 x).2
    simpa only [zero_smul,unit,one_smul,eq,registeredSymbolCut,Pi.neg_apply,neg_smul,
      d₀,φ,wave,carrier,cov,sharp,c,s,y,p,q,δ] using pair
  refine ⟨?_,?_,?_⟩
  · intro x
    dsimp only [J]
    rw [(split x).1,smul_add,add_sub_cancel_left]
  · intro x
    dsimp only [K]
    rw [(split x).2,smul_add,add_sub_cancel_left]
  · intro x hx dχ
    obtain ⟨sc,ss,_⟩ := registered_ground_carrier m (fun _ => 1) contDiff_const
      (fun _ _ => rfl) 0 w z
    have dc : DifferentiableAt ℝ c x := sc.differentiable (by simp) x
    have ds : DifferentiableAt ℝ s x := ss.differentiable (by simp) x
    have dy : DifferentiableAt ℝ y x :=
      (((hasFDerivAt_id x).sub_const z).const_smul ((d₀:ℝ)⁻¹)).differentiableAt
    have da : DifferentiableAt ℝ (fun t => a (y t)) x :=
      (a.smooth'.differentiable (by simp) _).comp x dy
    have db : DifferentiableAt ℝ (fun t => b (y t)) x :=
      (b.smooth'.differentiable (by simp) _).comp x dy
    have clock := registered_fine_slow_clock z d₀ ξ x
    have dp : DifferentiableAt ℝ p x :=
      (clock.1.differentiableAt.smul da).sub (clock.2.differentiableAt.smul db)
    have dq : DifferentiableAt ℝ q x :=
      (clock.1.differentiableAt.smul db).add (clock.2.differentiableAt.smul da)
    let L := sharp.toContinuousLinearEquiv.toContinuousLinearMap
    have low (r t : X → ℝ) (dr : DifferentiableAt ℝ r x) (dt : DifferentiableAt ℝ t x) :
        DifferentiableAt ℝ (registeredSymbolCut δ β r t) x :=
      ((dt.smul (differentiableAt_const (sharp (β 0)))).add
        (dr.smul (differentiableAt_const (sharp (β 1))))).const_smul δ
    have dJ : DifferentiableAt ℝ J x := by
      have re : (fun t => (cov t).1) = fun t =>
          registeredSymbolCut δ β c s t + (d₀:ℝ)^2 • L (p t) := funext fun t => (split t).1
      have d₁ : DifferentiableAt ℝ (fun t => (cov t).1) x := by
        rw [re]
        exact (low c s dc ds).add ((L.differentiableAt.comp x dp).const_smul _)
      exact dχ.smul d₁
    have dK : DifferentiableAt ℝ K x := by
      have im : (fun t => (cov t).2) = fun t =>
          registeredSymbolCut δ β s (-c) t + (d₀:ℝ)^2 • L (q t) := funext fun t => (split t).2
      have d₂ : DifferentiableAt ℝ (fun t => (cov t).2) x := by
        rw [im]
        exact (low s (-c) ds dc.neg).add ((L.differentiableAt.comp x dq).const_smul _)
      exact dχ.smul d₂
    constructor
    · refine (fields.1 hx).trans ?_
      simpa only [Pi.zero_apply,smul_zero,sub_zero,J,G,str,P,T] using
        registered_single_symbol N₀ z δ ξ β c s χ J x dc ds dχ dJ
    · refine (fields.2 hx).trans ?_
      simpa only [Pi.zero_apply,smul_zero,add_zero,K,G,str,P,T] using
        registered_single_symbol N₀ z δ ξ β s (-c) χ K x ds dc.neg dχ dK

#print axioms registered_first_draw_position

end RegisteredFirstDrawPosition

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
