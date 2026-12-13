import CriticalEmbedding.Feedback.ChargedTrace
import CriticalEmbedding.Feedback.RadialPivotData

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.MasterGroup Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open SmallEndpoint Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint
  PolynomialEndpoint
open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  NewBatch01 NewBatch06 NewBatch09 SignedPencils.P04
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {pos : 0 < n} {«D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos}
  {Nmin : Fin 2 → ℕ} {raw : «D».Inputs → M → ℝ} {z : NativeInteger n pos Nmin}
  {m : MasterChoices n} {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds χ : RetainedSite n («D».beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
  {code : Fin ((«D».beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {seed : UnitReferenceSeed (E:=CriticalEmbedding.E n) f}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {g₀ : Reference.Draft.Metric n M} {h₇ : 7 ≤ n}
  {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)} {s : ℝ} {dist : M → M → ℝ}
  {cb db : ℝ} {lim : M → ReferenceAmbient n}
  {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {core : RetainedSite n («D».beforePulse+1) → Set M}
  {copies : ClosedCopyPrograms «D».name core d ds}
  {L : Type*} [Fintype L]

open Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram

/-- The reader and the two-band moment comparison fit at every elected grade. -/
theorem registered_radial_order_bounds (n k grade : ℕ) :
    let depth := nativeGridFeedbackDepth n k
    let p := depth-520
    let N := quarticFeedbackBase grade depth (0:Fin 2).castSucc
    let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k grade)
      depth (0:Fin 2).castSucc+3
    N+p+5 ≤ J ∧ max 1 (J+513)+1 ≤ quarticFeedbackOrder grade depth := by
  intro depth p N J
  have orders := (PaidMaterialGrades.fixedFlight n).orders k grade
  have lower : 1 ≤ J := orders.1
  have upper : J+514 ≤ quarticFeedbackOrder grade depth := orders.2
  constructor
  · change grade+2*(depth+1)+p+5 ≤ grade+p+3+2*(depth+1)+3
    omega
  · omega

/-- Use the actual density width on both physical bands. The determinant
comparison can subsequently be used with any admissible row separation. -/
theorem OriginalChargedRowReturnAt.registered_width
    {n k : ℕ} {par : PhysicalFeedbackParameters n k} {C : {s:ℝ // 0<s}} {h : ℝ}
    (paid : OriginalChargedRowReturnAt par C h) :
    let e := blockExponent k
    let t := (1+32:ℝ)*h^(e/2-par.β-(e/640-par.β))
    let w := t/128
    w = (1+32:ℝ)*h^(e/2-e/640)/128 ∧
    0 < w ∧ w ≤ 1 ∧
    ∀ x : ℝ, (x=e ∨ x=e+2*par.β) →
      Real.sqrt (h^x) ≤ w ∧ ∀ Δ : ℝ, h^par.detLoss ≤ (C:ℝ)*Δ →
        Real.sqrt (h^x)/w ≤ Δ/2 := by
  intro e t w
  have scale : w = (1+32:ℝ)*h^(e/2-e/640)/128 := by
    dsimp only [w,t,e]
    rw [(physical_fixed_flight_loss par).2.2]
  refine ⟨scale,?_⟩
  rw [scale,show (1+32:ℝ)=33 by norm_num]
  have sep : h^par.detLoss ≤ (C:ℝ)*(h^par.detLoss/(C:ℝ)) := by
    rw [mul_comm]
    exact (div_mul_cancel₀ _ C.property.ne').symm.le
  have fixed := paid.2 _ e sep (.inl rfl)
  refine ⟨fixed.1,fixed.2.1,?_⟩
  intro x band
  exact ⟨(paid.2 _ x sep band).2.2.1,fun Δ enough => (paid.2 Δ x enough band).2.2.2⟩

#print axioms registered_radial_order_bounds
#print axioms OriginalChargedRowReturnAt.registered_width

/-- Use the same normalized row radius for the positive-width projection,
the masked Taylor correction and the determinant comparison. -/
theorem RegisteredFlightGain.observed_rows
    {k : ℕ} {par : PhysicalFeedbackParameters n k} {C : {t : ℝ // 0 < t}} {h : ℝ}
    (gain : RegisteredFlightGain par h) (row : OriginalChargedRowReturnAt par C h)
    (m : ℕ) {x : ℝ} (band : x = blockExponent k ∨ x = blockExponent k + 2 * par.β) :
    let «D» := nativeGridFeedbackDepth n k
    let P := «D»-520+1
    let Q := m+3*P
    let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k m) «D» (0:Fin 2).castSucc+3
    let t := (1+32:ℝ)*h^(blockExponent k/2-par.β-(blockExponent k/640-par.β))
    let b := t/128
    let d := Real.sqrt (h^x)
    0 < b ∧ b ≤ 1 ∧ 0 < d ∧ d ≤ b ∧ m+1 ≤ Q ∧ Q+1 ≤ quarticFeedbackOrder m «D» ∧
    Q+2 ≤ J ∧ d^2*(d/b)^(2*P) ≤ h^(2:ℝ) ∧ (d/b)^(Q+1) ≤ (d/b)^(2*P)*d^2 ∧
      ∀ Δ : ℝ, h^par.detLoss ≤ (C:ℝ)*Δ → d/b ≤ Δ/2 := by
  intro «D» P Q J t b d
  obtain ⟨scale,bp,b1,paid⟩ := row.registered_width
  have first := (paid x band).2
  obtain ⟨dp,db,source,_,orders⟩ := gain.2.2 x band
  obtain ⟨lo,hi,reader,taylor⟩ := orders m
  refine ⟨bp,b1,dp,(paid x band).1,lo,hi,reader,?_,?_,first⟩
  · rw [show b = _ from scale]
    exact source
  · rw [show b = _ from scale]
    exact taylor

#print axioms RegisteredFlightGain.observed_rows

/-- The constants may vary among the nodes. Only their weighted sum
must fit the price. Both mask-derivative terms belong in the model. -/
private theorem registered_sum_remainder
    {I : Type*} [Fintype I] (wt value model mask cost G : I → ℝ)
    {r h ε : ℝ} (hp : 0 < h) (hr : r ≤ h^(2:ℝ))
    (nonneg : ∀ i, 0 ≤ cost i) (decay : ∀ i, 0 ≤ G i)
    (localEstimate : ∀ i, ‖value i - model i‖ ≤ (mask i)^2 * (cost i * r * G i))
    (paid : (∑ i, ‖wt i‖ * (mask i)^2 * cost i * G i) * h^(7/8:ℝ) ≤ ε) :
    ‖(∑ i, wt i * value i) - ∑ i, wt i * model i‖ ≤ ε * h^(9/8:ℝ) := by
  let a := fun i => ‖wt i‖ * (mask i)^2 * cost i * G i
  have each (i : I) : ‖wt i * value i - wt i * model i‖ ≤ a i * h^(2:ℝ) := by
    rw [← mul_sub, norm_mul]
    have positive : 0 ≤ a i :=
      mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (nonneg i)) (decay i)
    calc
      _ ≤ ‖wt i‖ * ((mask i)^2 * (cost i * r * G i)) :=
        mul_le_mul_of_nonneg_left (localEstimate i) (norm_nonneg _)
      _ = a i * r := by dsimp only [a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr positive
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖wt i * value i - wt i * model i‖ := norm_sum_le _ _
    _ ≤ ∑ i, a i * h^(2:ℝ) := Finset.sum_le_sum fun i _ => each i
    _ = ((∑ i, a i) * h^(7/8:ℝ)) * h^(9/8:ℝ) := by
      rw [← Finset.sum_mul,mul_assoc,← Real.rpow_add hp,show (7/8:ℝ)+9/8=2 by norm_num]
    _ ≤ _ := mul_le_mul_of_nonneg_right paid (Real.rpow_pos_of_pos hp _).le

/-- At the actual narrow reference width the Taylor tail costs the square
of the incoming amplitude. This statement applies separately to either band
and to any finite list of angular, radial and lattice nodes. -/
theorem RegisteredFlightGain.sum_masked_remainders
    {k : ℕ} {par : PhysicalFeedbackParameters n k} {h : ℝ}
    (gain : RegisteredFlightGain par h) (hp : 0 < h) (m : ℕ)
    {x : ℝ} (band : x = blockExponent k ∨ x = blockExponent k + 2 * par.β)
    {I : Type*} [Fintype I] (wt value model mask cost G : I → ℝ)
    {eps : ℝ} (nonneg : ∀ i, 0 ≤ cost i) (decay : ∀ i, 0 ≤ G i) :
    let P := nativeGridFeedbackDepth n k-520+1
    let Q := m+3*P
    let b := 33*h^(blockExponent k/2-blockExponent k/640)/128
    let d := Real.sqrt (h^x)
    (∀ i, ‖value i - model i‖ ≤ (mask i)^2 * (cost i * (d/b)^(Q+1) * G i)) →
    (∑ i, ‖wt i‖ * (mask i)^2 * cost i * G i) * h^(7/8:ℝ) ≤ eps →
    ‖(∑ i, wt i * value i) - ∑ i, wt i * model i‖ ≤ eps * h^(9/8:ℝ) := by
  intro P Q b d localEstimate paid
  have bound : (d/b)^(Q+1) ≤ h^(2:ℝ) := by
    obtain ⟨_,_,a,_,p⟩ := gain.2.2 x band
    have hQ := (p m).2.2.2
    rw [show (1+32:ℝ) = 33 by norm_num] at a hQ
    exact hQ.trans ((mul_comm _ _).le.trans a)
  exact registered_sum_remainder wt value model mask cost G hp bound nonneg decay localEstimate paid

#print axioms RegisteredFlightGain.sum_masked_remainders

section RegisteredPlacedPrices
set_option backward.isDefEq.respectTransparency false
open PhysicalSiteSampling

local notation "V₀" => CriticalEmbedding.E n

/-- The annular exponent is fixed by the stage, before the amplitude,
the placement widths or the corrected angular rules are chosen. -/
def registeredExteriorDegree {k : ℕ} (par : PhysicalFeedbackParameters n k) : ℕ :=
  (exists_nat_gt ((2:ℝ)/par.β)).choose

theorem RegisteredFlightGain.placed_height
    {k : ℕ} {par : PhysicalFeedbackParameters n k} {h : ℝ}
    (gain : RegisteredFlightGain par h) (hp : 0 < h) (hs : h ≤ 1) (m : ℕ)
    {x : ℝ} (band : x = blockExponent k ∨ x = blockExponent k+2*par.β) :
    let Q := m+3*(nativeGridFeedbackDepth n k-520+1)
    let b := (1+32:ℝ)*h^(blockExponent k/2-blockExponent k/640)/128
    let d := Real.sqrt (h^x)
    let ρ := h^par.β
    ρ ∈ Ioc (0:ℝ) 1 ∧ (d/b)^(Q+1)+ρ^(registeredExteriorDegree par) ≤ 2*h^(2:ℝ) := by
  intro Q b d ρ
  obtain ⟨_,_,a,_,p⟩ := gain.2.2 x band
  have inner : (d/b)^(Q+1) ≤ h^(2:ℝ) := (p m).2.2.2.trans ((mul_comm _ _).le.trans a)
  have pay : 2 ≤ par.β * (registeredExteriorDegree par : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ par.beta_pos).mp (exists_nat_gt ((2:ℝ)/par.β)).choose_spec).le
  have outer : ρ^(registeredExteriorDegree par) ≤ h^(2:ℝ) := by
    unfold ρ
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp hs pay
  rw [two_mul]
  exact ⟨⟨Real.rpow_pos_of_pos hp _,Real.rpow_le_one hp.le hs par.beta_pos.le⟩,add_le_add inner outer⟩

private theorem registered_node_sum
    {I : Type*} [Fintype I] (wt : I → ℝ) (nn : ∀ i, 0 ≤ wt i)
    (err : I → V₀ → ℝ) (m : ℕ) (δ : {s:ℝ // 0<s}) (fee : V₀ → ℝ)
    (point : ∀ i, ContDiff ℝ ∞ (err i) ∧ ∀ z, ∀ j ≤ m,
      (δ:ℝ)^j * ‖iteratedFDeriv ℝ j (err i) z‖ ≤ fee z) :
    let total := fun z => ∑ i, wt i • err i z
    ContDiff ℝ ∞ total ∧ ∀ z, ∀ j ≤ m,
      (δ:ℝ)^j * ‖iteratedFDeriv ℝ j total z‖ ≤ (∑ i, wt i)*fee z := by
  intro total
  let piece := fun i z => wt i • err i z
  have reg (i) : ContDiff ℝ ∞ (piece i) := (point i).1.const_smul _
  refine ⟨ContDiff.sum (s:=Finset.univ) (fun i _ => reg i),?_⟩
  intro z j hj
  change _*‖iteratedFDeriv ℝ j (fun y => ∑ i, piece i y) z‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => (reg i).contDiffAt.of_le (by simp))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg δ.property.le _)).trans
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  unfold piece
  rw [iteratedFDeriv_const_smul_apply' ((point i).1.contDiffAt.of_le (by simp)),
    norm_smul,Real.norm_of_nonneg (nn i),mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((point i).2 z j hj) (nn i)

private theorem registered_grid_sum (count m : ℕ) (K : Set V₀) (ck : IsCompact K)
    (step d δ : {s:ℝ // 0<s}) (fine : (step:ℝ) ≤ d) (rate B : ℝ)
    (positive : 0 < rate) (nn : 0 ≤ B) :
    let sites := physicalLatticeSites K ck step
    let I := Fin count × ↥sites
    let enum := (Fintype.equivFin I).symm
    let center := fun l => physicalLatticeSite (step:ℝ) (enum l).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let lattice := (exists_original_physical_gaussian_lattice_mass n rate positive).choose
    ∀ row : Fin (Fintype.card I) → V₀ → ℝ,
    (∀ l, ContDiff ℝ ∞ (row l) ∧ ∀ z, ∀ j ≤ m, (δ:ℝ)^j*‖iteratedFDeriv ℝ j (row l) z‖ ≤
      jac*B*Real.exp (-rate*‖primaryOffset (center l) d z‖^2)) →
    let total := fun z => ∑ l, row l z
    ContDiff ℝ ∞ total ∧ WeightedJetBound m δ univ total ((count:ℝ)*B*lattice) := by
  intro sites I enum center jac lattice row point total
  have fee := (exists_original_physical_gaussian_lattice_mass n rate positive).choose_spec
  refine ⟨ContDiff.sum (s:=Finset.univ) (fun l _ => (point l).1),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) nn) fee.1.le,?_⟩
  intro j hj z _
  let φ := fun a : Fin n → ℤ => Real.exp (-rate*‖siteOffset d z (physicalLatticeSite (step:ℝ) a)‖^2)
  have mass : jac*(∑ a ∈ sites, φ a) ≤ lattice := fee.2 K ck step d z d.property fine
  let pay := fun a : I => jac*B*φ a.2.val
  have per (l) : (δ:ℝ)^j*‖iteratedFDeriv ℝ j (row l) z‖ ≤ pay (enum l) := (point l).2 z j hj
  unfold total
  rw [iteratedFDeriv_fun_sum_apply (fun l _ => (point l).1.contDiffAt.of_le (by simp))]
  calc
    _ ≤ (δ:ℝ)^j*∑ l, ‖iteratedFDeriv ℝ j (row l) z‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg δ.property.le _)
    _ ≤ ∑ l, pay (enum l) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l _ => per l
    _ = ∑ a : I, pay a := enum.sum_comp _
    _ = (count:ℝ)*B*(jac*∑ a ∈ sites, φ a) := by
      change (∑ a : Fin count × ↥sites, jac*B*φ a.2.val) = _
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_coe_sort,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left mass (mul_nonneg (Nat.cast_nonneg _) nn)

theorem registered_placed_strength
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {h₀ : ℕ} {j₁ : S ≃ₗ[ℝ] SymmetricSquare V₀} {met₁ : S ≃L[ℝ] StrongDual ℝ S}
    {host : L → Type*} {law₁ : ∀ i, host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body₁ : ∀ i, host i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h₀) (Hh:=host (own x))
      base (own x) j₁ met₁ (law₁ (own x)) (body₁ (own x)) r₀ x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels)
    (order p J : ℕ) (scalar : ℝ) (a : Fin (R i.val).packet.count)
    (d w : {s:ℝ // 0<s}) (small : (d:ℝ) ≤ w) (c : V₀) (hc : c ∈ (E₀.equation R i).domain)
    (fees : ℕ → ℝ × ℝ)
    (source : ∀ j ≤ p, WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z => (w:ℝ)^j • (E₀.sharedTargets R order scalar j).densityRead R E₀ order j scalar i a z) (fees j).2) :
    max 0 (E₀.actualStrength R order p scalar i a d c) ≤ physicalDensityPolynomialFee p 0 fees := by
  let coef:=fun j:ℕ=>(E₀.sharedTargets R order scalar j).densityRead R E₀ order j scalar i a c
  have one : (d:ℝ)/(w:ℝ)≤1 := (div_le_one w.property).mpr small
  have point (j : Fin (p+1)) : (d:ℝ)^j.val*coef j.val≤|(fees j.val).2| := by
    have h := (source j.val (Nat.le_of_lt_succ j.isLt)).2 0 (Nat.zero_le _) c hc
    have weight : |(w:ℝ)^j.val*coef j.val| ≤ (fees j.val).2 := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs,smul_eq_mul,coef] using h
    calc
      _ ≤ |(d:ℝ)^j.val*coef j.val| := le_abs_self _
      _ = ((d:ℝ)/(w:ℝ))^j.val*|(w:ℝ)^j.val*coef j.val| := by
        rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos d.property,abs_of_pos w.property,div_pow]
        field_simp [pow_ne_zero j.val w.property.ne'] <;> ring
      _ ≤ |(w:ℝ)^j.val*coef j.val| :=
        mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (div_nonneg d.property.le w.property.le) one)
      _ ≤ _ := weight.trans (le_abs_self _)
  have strength : E₀.actualStrength R order p scalar i a d c≤physicalDensityPolynomialFee p 0 fees := by
    simpa only [ReachedGaussianPartition.actualStrength,physicalDensityPolynomialFee,coef,pow_zero,one_pow,one_mul]
      using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>point j)
  have nonneg : 0≤physicalDensityPolynomialFee p 0 fees := by
    unfold physicalDensityPolynomialFee
    exact Finset.sum_nonneg (fun _ _=>by positivity)
  exact max_le nonneg strength

/-- The same spatial Jacobian, sheet density, positive strength and angular
weights as in the charged primary. The Gaussian lattice estimate pays every
center without charging the number of grid sites or angular nodes. -/
theorem RegisteredFlightGain.placed_room_jets
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {h₀ : ℕ} {j₁ : S ≃ₗ[ℝ] SymmetricSquare V₀} {met₁ : S ≃L[ℝ] StrongDual ℝ S}
    {host : L → Type*} {law₁ : ∀ i, host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body₁ : ∀ i, host i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h₀) (Hh:=host (own x))
      base (own x) j₁ met₁ (law₁ (own x)) (body₁ (own x)) r₀ x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels)
    (order p J m : ℕ) (scalar : ℝ) {k : ℕ} {par : PhysicalFeedbackParameters n k}
    {h : ℝ} (gain : RegisteredFlightGain par h) (hp : 0 < h) (hs : h ≤ 1)
    {x : ℝ} (band : x=blockExponent k ∨ x=blockExponent k+2*par.β)
    (w : {s:ℝ // 0<s}) (small : Real.sqrt (h^x) ≤ (w:ℝ)) (fees : ℕ → ℝ × ℝ)
    (source : ∀ a, ∀ j ≤ p, WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z => (w:ℝ)^j • (E₀.sharedTargets R order scalar j).densityRead R E₀ order j scalar i a z) (fees j).2)
    (mass : ℝ≥0) (lawMass : (E₀.gaussian R order i).law₀.real univ ≤ (mass:ℝ))
    (sheetMass : ∀ a, ((R i.val).packet.density a:ℝ) ≤ (mass:ℝ))
    (rate A : ℝ) (positive : 0 < rate) (ha : 0 ≤ A) :
    let Q := m+3*(nativeGridFeedbackDepth n k-520+1)
    let b := (1+32:ℝ)*h^(blockExponent k/2-blockExponent k/640)/128
    let d := Real.sqrt (h^x)
    let ρ := h^par.β
    let step : {s:ℝ // 0<s} := ⟨d*ρ,mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp x))
      (Real.rpow_pos_of_pos hp _)⟩
    let δ : {s:ℝ // 0<s} := ⟨h^x,Real.rpow_pos_of_pos hp _⟩
    let I := E₀.chargedGridIndex R i step
    let key := (Fintype.equivFin I).symm
    let c := fun l => physicalLatticeSite (step:ℝ) (key l).2.val
    let coeff := fun l => ((step:ℝ)/d)^n*((R i.val).packet.density (key l).1:ℝ)*
      max 0 (E₀.actualStrength R order p scalar i (key l).1 d (c l))
    let lattice := (exists_original_physical_gaussian_lattice_mass n rate positive).choose
    let cost := ((R i.val).packet.count:ℝ)*((mass:ℝ)*mass*physicalDensityPolynomialFee p 0 fees*
      (A*(2*h^(2:ℝ))))*lattice
    ∀ atoms : Fin (Fintype.card I) → OriginalAngularAtoms (E₀.gaussian R order i).law₀,
    ∀ err : ∀ l, Fin (atoms l).count → V₀ → ℝ,
    (∀ l a, ContDiff ℝ ∞ (err l a) ∧ ∀ z, ∀ j ≤ m,
      (d^2)^j * ‖iteratedFDeriv ℝ j (err l a) z‖ ≤
        A*((d/b)^(Q+1)+ρ^(registeredExteriorDegree par))*Real.exp (-rate*‖primaryOffset (c l) d z‖^2)) →
    let total := fun z => ∑ l, ∑ a, ((atoms l).weight a * coeff l) • err l a z
    ContDiff ℝ ∞ total ∧ WeightedJetBound m δ univ total cost := by
  intro Q b d ρ step δ I key c coeff lattice cost atoms err point total
  obtain ⟨hr,flight⟩ := gain.placed_height hp hs m band
  have dp : 0 < d := Real.sqrt_pos.mpr δ.property
  have sq : d^2 = (δ:ℝ) := Real.sq_sqrt δ.property.le
  let width : {s:ℝ // 0<s} := ⟨d,dp⟩
  have fine : (step:ℝ) ≤ d := mul_le_of_le_one_right dp.le hr.2
  let jac := ((step:ℝ)/d)^n
  have jn : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le dp.le) _
  let price := physicalDensityPolynomialFee p 0 fees
  have pn : 0 ≤ price := by
    unfold price physicalDensityPolynomialFee
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  let F₀ := A*(2*h^(2:ℝ))
  let B := (mass:ℝ)*mass*price*F₀
  have fn : 0 ≤ F₀ := mul_nonneg ha (by positivity)
  have bn : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg mass.property mass.property) pn) fn
  let row := fun l z => ∑ a, ((atoms l).weight a*coeff l) • err l a z
  refine registered_grid_sum (R i.val).packet.count m
    (Metric.closedBall (R i.val).center (E₀.width i.val)) (isCompact_closedBall _ _)
    step width δ fine rate B positive bn row ?_
  intro l
  let a := (key l).1
  let D₀ := ((R i.val).packet.density a:ℝ)
  let strength := max 0 (E₀.actualStrength R order p scalar i a d (c l))
  have dn : 0 ≤ D₀ := ((R i.val).packet.density a).property
  have sn : 0 ≤ strength := le_max_left ..
  have cn : 0 ≤ coeff l := mul_nonneg (mul_nonneg jn dn) sn
  have hc : c l ∈ (E₀.equation R i).domain := (E₀.buffer i.val).2.trans inter_subset_left
    ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (key l).2.property)
  have priceBound : strength ≤ price :=
    registered_placed_strength R E₀ i order p J scalar a width w small (c l) hc fees (source a)
  let weight := fun r => (atoms l).weight r*coeff l
  have wn (r) : 0 ≤ weight r := mul_nonneg ((atoms l).positive r).le cn
  have sum : (∑ r, weight r) ≤ (mass:ℝ)*(jac*mass*price) := by
    dsimp only [weight]
    rw [← Finset.sum_mul]
    exact mul_le_mul ((atoms l).mass.le.trans lawMass)
      (mul_le_mul (mul_le_mul_of_nonneg_left (sheetMass a) jn) priceBound sn
        (mul_nonneg jn mass.property)) cn mass.property
  let G := fun z => Real.exp (-rate*‖primaryOffset (c l) d z‖^2)
  have each (r) : ContDiff ℝ ∞ (err l r) ∧ ∀ z, ∀ j ≤ m,
      (δ:ℝ)^j*‖iteratedFDeriv ℝ j (err l r) z‖ ≤ F₀*G z := by
    refine ⟨(point l r).1,?_⟩
    intro z j hj
    rw [← sq]
    exact ((point l r).2 z j hj).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left flight ha) (Real.exp_pos _).le)
  obtain ⟨reg,all⟩ := registered_node_sum weight wn (err l) m δ (fun z => F₀*G z) each
  refine ⟨reg,?_⟩
  intro z j hj
  apply (all z j hj).trans
  apply (mul_le_mul_of_nonneg_right sum (mul_nonneg fn (Real.exp_pos _).le)).trans
  change (mass:ℝ)*(jac*mass*price)*(F₀*G z) ≤ jac*B*G z
  unfold B
  exact le_of_eq (by ring)

#print axioms RegisteredFlightGain.placed_room_jets

end RegisteredPlacedPrices

section RegisteredMeasuredTensorPackets
set_option backward.isDefEq.respectTransparency false
open PhysicalSiteSampling CriticalEmbedding.Coefficients.Continuation
local notation "V₁" => CriticalEmbedding.E n

/-- A single room, at its own corrected atoms. The returned fields and
the retained Taylor terms come from the same selected history. Neither
the observer nor the grid index occurs in the Gaussian constants. -/
theorem ReachedGaussianPartition.registered_placed_tensor_sum
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare V₁} {met : S ≃L[ℝ] StrongDual ℝ S}
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {q : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r δ₁ : ℝ} {hδ : 0 < δ₁} {small : δ₁ ≤ r}
    {book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=q) (fields:=fields) j₀ basis₀ chart
      met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r}
    {bank : book.Anchors δ₁ hδ small}
    {qFrame : ℕ} {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L} {radius : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h:=qFrame)
      (Hh:=nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B' q (fun i x => (fields.2.1 i x).2) (chart (owner xm)) j₀
        g (originalCutoffBody atlas chart (owner xm)))
      site (owner xm) j₀ met
      (nativeRadialLaws (fun _ k => (volume:Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) radius xm)
    (E₀ : ReachedGaussianPartition R) (kept : E₀.width = fun x => (R x).radius/2)
    (i : ↥E₀.labels) (trace : OriginalRadialRoomTrace (δ₁:=δ₁) bank (R i.val) true)
    (imm : ∀ z ∈ (R i.val).normal.domain, Function.Injective
      (fderiv ℝ (site.reference ∘ ((site.chart (owner i.val)).symm : V₁ → M)) z))
    {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S)
    {k : ℕ} (par : PhysicalFeedbackParameters n k) (order s N : ℕ)
    (ε₀ : ℝ) (pos₀ : 0 < ε₀) :
    let P := (R i.val).packet
    let basis := chargedKernelBasis P
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let p := nativeGridFeedbackDepth n k-520
    let Q := N+3*(p+1)
    let depth := registeredExteriorDegree par
    ∃ (rate : ℝ) (positive : 0 < rate), ∃ A ≥ (0:ℝ), ∀ (h : ℝ) (hp : 0 < h), h ≤ 1 →
    RegisteredFlightGain par h → ∀ det : {v:ℝ // 0<v}, OriginalChargedRowReturnAt par det h →
    ∀ x : ℝ, (x=blockExponent k ∨ x=blockExponent k+2*par.β) →
    (∀ j, E₀.admitsBand R order par x h i j) →
    let b := (1+32:ℝ)*h^(blockExponent k/2-blockExponent k/640)/128
    let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp x)⟩
    let ρ₀ := h^par.β
    let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*ρ₀,mul_pos d₀.property (Real.rpow_pos_of_pos hp _)⟩
    let δ₀ : {s:ℝ // 0<s} := ⟨h^x,Real.rpow_pos_of_pos hp _⟩
    let I := E₀.chargedGridIndex R i step
    let key := (Fintype.equivFin I).symm
    let c := fun g => physicalLatticeSite (step:ℝ) (key g).2.val
    ∀ w : {s:ℝ // 0<s}, (w:ℝ) = b → E₀.PhysicalBumps R w → (site.scale:ℝ) ≤ 1 →
    ∀ (J : ℕ) (scalar : ℝ) (fees : ℕ → ℝ × ℝ),
    (∀ j, ∀ r ≤ p, WeightedJetBound (J-r) w (E₀.equation R i).domain
      (fun z => (w:ℝ)^r • (E₀.sharedTargets R order scalar r).densityRead R E₀ order r scalar i j z) (fees r).2) →
    ∀ mass : ℝ≥0, (E₀.gaussian R order i).law₀.real univ ≤ (mass:ℝ) →
    (∀ j, (P.density j:ℝ) ≤ (mass:ℝ)) →
    let coeff := fun g => ((step:ℝ)/(d₀:ℝ))^n*(P.density (key g).1:ℝ)*
      max 0 (E₀.actualStrength R order p scalar i (key g).1 d₀ (c g))
    let lattice := (exists_original_physical_gaussian_lattice_mass n rate positive).choose
    let cost := (P.count:ℝ)*((mass:ℝ)*mass*physicalDensityPolynomialFee p 0 fees*
      (A*(2*h^(2:ℝ))))*lattice
    ∀ atoms : Fin (Fintype.card I) → OriginalAngularAtoms (E₀.gaussian R order i).law₀,
    (∀ g r, let j := (key g).1
      Endpoint.SpectralSeparated (P.fieldRatio j (c g) (P.key j ((atoms g).point r))) ε₀) →
    let certified := fun (g : Fin (Fintype.card I)) (r : Fin (atoms g).count)
        (U : FixedGaussianMaterial site) (model : Fin n → Fin n → V₁ → ℝ) =>
      let j := (key g).1
      let θ₀ := (atoms g).point r
      let «D» := chargedRadialKeys (P.sheet j) (P.arity j)
      let T := chargedJointMaterial P j «D» (trace.basis_eq (anchors:=bank) (q:=q))
        (fun y hy t => trace.sheet_kernel_dimension (anchors:=bank) (q:=q) j y hy t)
      let q₀ := (c g,«D».lift (P.key j θ₀).val)
      U.source = owner i.val ∧ U.center = c g ∧ U.width = d₀ ∧
      U.frequency = (((E₀.gaussian R order i).menu j).mark θ₀ ((d₀:ℝ),c g)).frequency ∧
      ∃ (rank : ℕ) (probe : Matrix (Fin rank) (Fin n) ℂ)
        (cols : Matrix (Fin n) (Fin rank) ℂ) (W : T.ImageWindow basis probe cols),
      q₀ ∈ W.parameters ∧
      ∃ (η : V₁ → ℝ) (dom : q₀ ∈ T.domain)
        (B : PositiveForwardMaterial site (owner i.val) (R i.val).normal.stress site.σ
          (site.reference ∘ ((site.chart (owner i.val)).symm : V₁ → M)) (R i.val).normal.frame
          (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)) (T.hessian q₀)
          (T.sample q₀ dom).2.2.1 (T.sample q₀ dom).2.2.2.2.1 (T.frequency q₀)
          (T.history basis probe cols s q₀ dom) (R i.val).ground.cut η ρ₀ (c g) d₀),
      B.placed = U ∧
      ∀ a l : Fin n,
      let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
      model a l = fun y : V₁ => frechetTaylor (iteratedFDeriv ℝ 0 E₁) Q
        ((((0,(q₀,b)),c g) : (ℝ × ((V₁ × NativeMarkSource 96 (P.arity j)) × ℝ)) × V₁),y)
        (((d₀:ℝ)/b) • (((1,0),b • y),0)) 0
    let error := fun g (U : FixedGaussianMaterial site) (model : Fin n → Fin n → V₁ → ℝ) (a l : Fin n) (y : V₁) =>
      let u := EuclideanSpace.basisFun (Fin n) ℝ a
      let v := EuclideanSpace.basisFun (Fin n) ℝ l
      let w := primaryOffset (c g) d₀ y
      chargedMaskedGram U mask w u v -
        chargedMaskedModel U mask w u v (((R i.val).ground.cut (ρ₀ • w))^2*model a l w)
    ∃ (placed : ∀ g, Fin (atoms g).count → FixedGaussianMaterial site)
      (model : ∀ g, Fin (atoms g).count → Fin n → Fin n → V₁ → ℝ),
    (∀ g r, certified g r (placed g r) (model g r)) ∧
    ∀ a l : Fin n,
    let total := fun y => ∑ g, ∑ r, ((atoms g).weight r*coeff g) •
      error g (placed g r) (model g r) a l y
    ContDiff ℝ ∞ total ∧ WeightedJetBound N δ₀ univ total cost := by
  intro P basis mask p Q depth
  obtain ⟨rate,positive,A,ha,buy⟩ :=
    ReachedGaussianPartition.charged_registered_angles_tensor_jets
      (parameter:=q) (book₀:=book) (anchors₀:=bank) R E₀ kept i trace imm tensorBasis
      order s N Q depth ε₀ pos₀
  refine ⟨rate,positive,A,ha,?_⟩
  intro h hp hs gain det row x band admission b d₀ ρ₀ step δ₀ I key c w eq bumps one
    J scalar fees source mass lawMass sheetMass coeff lattice cost atoms separated certified error
  have each (g : Fin (Fintype.card I)) (r : Fin (atoms g).count) :
      ∃ (U : FixedGaussianMaterial site) (model : Fin n → Fin n → V₁ → ℝ),
      certified g r U model ∧ ∀ a l : Fin n, ContDiff ℝ ∞ (error g U model a l) ∧
      ∀ y, ∀ j ≤ N, ((d₀:ℝ)^2)^j*‖iteratedFDeriv ℝ j (error g U model a l) y‖ ≤
        A*(((d₀:ℝ)/b)^(Q+1)+ρ₀^depth)*Real.exp (-rate*‖primaryOffset (c g) d₀ y‖^2) := by
    let j := (key g).1
    let θ₀ := (atoms g).point r
    let «D» := chargedRadialKeys (P.sheet j) (P.arity j)
    let T := chargedJointMaterial P j «D» (trace.basis_eq (anchors:=bank) (q:=q))
      (fun y hy t => trace.sheet_kernel_dimension (anchors:=bank) (q:=q) j y hy t)
    let q₀ := (c g,«D».lift (P.key j θ₀).val)
    obtain ⟨_,_,_,_,_,rank,probe,cols,W,hit,η,dom,B,src,center,width,freq,paid⟩ :=
      buy j k par h hp hs x band (admission j) det row (key g) θ₀ (separated g r)
    let model := fun (a l : Fin n) (y : V₁) => frechetTaylor (iteratedFDeriv ℝ 0
      (chargedReceiver tensorBasis T basis probe cols s a l)) Q
      ((((0,(q₀,b)),c g) : (ℝ × ((V₁ × NativeMarkSource 96 (P.arity j)) × ℝ)) × V₁),y)
      (((d₀:ℝ)/b) • (((1,0),b • y),0)) 0
    exact ⟨B.placed,model,⟨src,center,width,freq,rank,probe,cols,W,hit,η,dom,B,rfl,fun _ _ => rfl⟩,
      paid w eq bumps one⟩
  choose placed model declared good using each
  refine ⟨placed,model,declared,?_⟩
  intro a l
  have fits : Real.sqrt (h^x) ≤ (w:ℝ) := by
    rw [eq]
    exact (gain.2.2 x band).2.1
  exact RegisteredFlightGain.placed_room_jets R E₀ i order p J N scalar gain hp hs band
    w fits fees source mass lawMass sheetMass rate A positive ha atoms
    (fun g r => error g (placed g r) (model g r) a l) (fun g r => good g r a l)

#print axioms ReachedGaussianPartition.registered_placed_tensor_sum

/-- Read the source-chart bound with the numerical reserve supplied by the
registered stage. The expenditure remains explicit even if the Gaussian
rate and the history coefficients vary with the room. -/
theorem registered_placed_tensor_payment
    {h x ε loss W : ℝ} (hp : 0 < h)
    (reserve : ∀ U weight : ℝ, 0 ≤ U → U*ε ≤ 1 → weight ≤ U*h^(-loss) →
      weight*h^(7/8:ℝ) ≤ ε)
    (wn : 0 ≤ W) (budget : W*ε ≤ 1)
    (count N p : ℕ) (mass : ℝ≥0) (fees : ℕ → ℝ × ℝ) (A lattice : ℝ)
    (total : V₁ → ℝ) :
    let δ₀ : {s:ℝ // 0<s} := ⟨h^x,Real.rpow_pos_of_pos hp _⟩
    let cost := (count:ℝ)*((mass:ℝ)*mass*physicalDensityPolynomialFee p 0 fees*
      (A*(2*h^(2:ℝ))))*lattice
    let factor := 2*(count:ℝ)*((mass:ℝ)*mass*physicalDensityPolynomialFee p 0 fees*A)*lattice
    WeightedJetBound N δ₀ univ total cost → factor ≤ W*h^(-loss) →
    WeightedJetBound N δ₀ univ total (ε*h^(9/8:ℝ)) := by
  intro δ₀ cost factor localJet bound
  have small : cost ≤ ε*h^(9/8:ℝ) := calc
    _ = factor*h^(2:ℝ) := by dsimp only [factor,cost]; ring
    _ = (factor*h^(7/8:ℝ))*h^(9/8:ℝ) := by
      rw [mul_assoc,← Real.rpow_add hp,show (7/8:ℝ)+9/8=2 by norm_num]
    _ ≤ _ := mul_le_mul_of_nonneg_right (reserve W factor wn budget bound) (Real.rpow_pos_of_pos hp _).le
  exact ⟨localJet.1.trans small,fun j hj z hz => (localJet.2 j hj z hz).trans small⟩

#print axioms registered_placed_tensor_payment

end RegisteredMeasuredTensorPackets

private theorem registered_first_eq {h k : ℝ}
    {hp : 0 < h} {hs : h < 1} {kp : 0 < k} {ks : k < 1} (same : h = k) :
    PhysicalIterationState.first (n:=n) (M:=M) h hp hs =
      PhysicalIterationState.first (n:=n) (M:=M) k kp ks := by
  subst k
  rfl

/-- All centers keep their entrance after spending the positive-stage
budgets. The terminal map, slope and finite installation are unchanged. -/
theorem EmbeddedMetricStart.registered_actual_caps
    {atlas : BufferedScalarAtlas L n M} {chosen : PhysicalTransferBlocks atlas}
    {initial : ℕ → ℝ} {hp : ∀ j, 0 < initial j} {room : ℝ} {positive : 0 < room}
    {height₀ : M → CriticalEmbedding.E ((n-2)*(n-1)/2)}
    {Fout : M → CriticalEmbedding.E (criticalDim n)}
    {e : Installation.FiniteInstallationFamily.Scale} {slope : ℝ}
    (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=hp) (guard:=room) (hg:=positive) height₀ cb db Fout e slope)
    (caps : ℕ → ℝ) (capsPos : ∀ j, 0 < caps j) (atZero : caps 0 = initial 0)
    (same : installedQuarticAmplitude atlas chosen caps room positive =
      installedQuarticAmplitude atlas chosen initial room positive) :
    EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=caps)
      (hα:=capsPos) (guard:=room) (hg:=positive) height₀ cb db Fout e slope := by
  obtain ⟨smooth,closed,margin,finite,enter⟩ := installed
  refine ⟨smooth,closed,margin,finite,?_⟩
  intro centers
  obtain ⟨small,table,entered,elliptic,zero,low⟩ := enter centers
  refine ⟨small,?_,?_⟩
  · intro i y hy j hj
    exact (table i y hy j hj).trans_eq same.symm
  · have old := installedQuarticAmplitude_spec atlas chosen initial hp room positive
    have fresh := installedQuarticAmplitude_spec atlas chosen caps capsPos room positive
    rw [registered_first_eq (n:=n) (M:=M) (hp:=fresh.1) (hs:=fresh.2.1)
      (kp:=old.1) (ks:=old.2.1) same]
    have paid : installedQuarticAmplitude atlas chosen initial room positive ≤
        finiteExitCap atlas chosen caps room positive 0 := by
      rw [finiteExitCap_congr_at atlas chosen caps initial room positive 0 atZero]
      exact entered.2.2.2.1
    exact ⟨⟨entered.1,entered.2.1,entered.2.2.1,paid,entered.2.2.2.2⟩,elliptic,zero,low⟩

#print axioms EmbeddedMetricStart.registered_actual_caps

theorem registered_degree_schedule (parAt : ∀ k, PhysicalFeedbackParameters n k)
    (required : ℕ → ℝ) :
    ∃ degrees : ℕ → ℕ, ∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β := by
  choose d large using fun k : ℕ => exists_nat_gt (max (required k) (9/8:ℝ) / (parAt k).β)
  refine ⟨fun k => d k + 1,?_⟩
  intro k
  have more : (d k:ℝ) < ((d k+1+1:ℕ):ℝ) := by exact_mod_cast (show d k < d k+1+1 by omega)
  have gap := (div_lt_iff₀ (parAt k).beta_pos).mp ((large k).trans more)
  exact ⟨Nat.succ_pos _,(le_max_left _ _).trans_lt gap,(le_max_right _ _).trans_lt gap⟩

theorem registered_charge_at {P : RegisteredRadialCharges → Prop}
    (paid : radialChargeRequest true P) (charges : RegisteredRadialCharges) : P charges := by
  change ∀ c, P c at paid
  exact paid charges

theorem registered_row_at {entry h : ℝ} {P : Prop}
    (paid : registeredReturnAt true entry h P) : h ≤ entry ∧ P := paid

/-- Pass the installed immersion through a chart of this atlas. -/
private theorem registered_chart_derivative
    (F : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    (inj : ∀ x, Function.Injective
      (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) F x))
    (ob : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (valid : ob ∈ IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M) :
    ∀ z ∈ ob.target, Function.Injective
      (fderiv ℝ (F ∘ (ob.symm : CriticalEmbedding.E n → M)) z) := by
  intro z hz
  have charts : ob.MDifferentiable 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas valid).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas valid).mdifferentiableOn (by simp)⟩
  have inv : Function.Injective (inverseChartTangent ob z) :=
    (charts.symm.mfderiv_injective hz).comp (tangentSpaceCastModel 𝓘(ℝ,CriticalEmbedding.E n) z).symm.injective
  intro u v eq
  rw [fderiv_chart_repr_apply F ob valid hz ((smooth _).mdifferentiableAt (by simp)) u,
      fderiv_chart_repr_apply F ob valid hz ((smooth _).mdifferentiableAt (by simp)) v] at eq
  exact inv ((inj (ob.symm z))
    ((tangentSpaceCastModel 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) (F (ob.symm z))).injective eq))

/-- The measured source uses the smoothed reference of the same site. Its
immersion applies on the entire target of each physical chart. -/
theorem registered_sheet_immersion
    {atlas : BufferedScalarAtlas L n M} {centers : L → CriticalEmbedding.E n}
    {e : {v : ℝ // 0 < v}} {blocks : ℕ → TransferBlock}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {slope L₀ α₀ guard : ℝ}
    {stage order : ℕ} {state : PhysicalIterationState (n:=n) (M:=M)}
    (source : PhysicalCorrectionOrderAt atlas centers e blocks g Fout slope L₀ α₀ guard stage order state)
    (geometry : MixedPriceGeometry atlas) (small : (e:ℝ) ≤ 1)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (slopePos : 0 < slope) (slopeOne : slope ≤ 1) (par : PhysicalFeedbackParameters n stage)
    (phase : L → (ℕ ⊕ ℕ) → CriticalEmbedding.E n → ℝ) (wave : L → (ℕ ⊕ ℕ) → ℝ) :
    let site := physicalMixedSite atlas geometry centers e small (blocks stage) g Fout smooth
      slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
    ∀ i z, z ∈ (site.chart i).target → Function.Injective
      (fderiv ℝ (site.reference ∘ ((site.chart i).symm : CriticalEmbedding.E n → M)) z) := by
  intro site i
  exact registered_chart_derivative site.reference site.smooth (source.native_source small).2.1
    (site.chart i) (nativeChart_mem_maximalAtlas (atlas.smoothChart i) (centers i) e)

#print axioms registered_sheet_immersion

attribute [local instance 2500] registeredRootRiemannianENorm

/-- Intersect the elected state budgets with the feedback budgets of the
same installation. The zeroth entry, reference table and both bands are
retained, along with the measured order for the smoothed reference. -/
theorem OriginalRadialPrimaryInstallationAt.registered_stage_receipts_with_source_at
    {keepPivot : Bool}
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (installed : OriginalRadialPrimaryInstallationAt keepPivot true (tol:=tol)
      (j₀:=registeredMaterialTensor n) (basis₀:=basis₀) (chart:=chart)
      (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k => nativeSamplingUnitBall k)
      (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
      (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») r) :
    ∃ book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=p) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true keepPivot ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) g atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ shapeOrder : ℕ, ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ collar : PrefixChartCollars atlas «D».beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k) (required : ℕ → ℝ),
    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : L, Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧
    ∀ K tolerance : ℝ, 0 ≤ K → 0 < tolerance →
    ∀ (costs : ℕ → NativeGridSeedCosts) (charges : RegisteredRadialCharges),
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance g atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ held τ : ℝ, ∃ t : Fin («D».beforePulse+1) → ℝ,
    ∃ A price η : ℝ, ∃ u : M → ReferenceAmbient n,
    let rat := fun k : Fin «D».beforePulse => prefixRatio t k.castSucc
    let rp₀ := prefixRatio t (Fin.last «D».beforePulse)
    let rt₀ := totalRatio τ t
    let debit := electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
      (fun _ _ => 1) rat rp₀ rt₀ held
    ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f (debit.family (n:=n) A) A price η u,
    let slope := A*rt₀
    ∃ slopePos : 0 < slope, ∃ slopeOne : slope ≤ 1,
    ∃ (widths : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
      (pulse e : Installation.FiniteInstallationFamily.Scale),
    ∃ widthSmall : (e:ℝ) ≤ 1,
    let data₀ := innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
    let cols₀ := actualGraphColumns data₀ f u (inventoryHeight «D» height) s
      pl.immersive pl.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
    let trajectory := realize (n:=n) data₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
      widths (fun k => A*rat k) pulse (A*rp₀)
    ∃ doors : ∀ k ≤ «D».beforePulse, ProjectionDoor (n:=n) (trajectory k).F (trajectory (k+1)).F,
    let Fout := originalMeasuredTerminalMap (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (blocks:=chosen) (analytic:=initial) (hα:=weightInitialAllowance_pos req hmc)
      (guard:=room) (hg:=positive) ∧
    ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
    (∀ (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      dist = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal)),
     EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=weightInitialAllowance_pos req hmc) (guard:=room) (hg:=positive)
      (fun x => s • height x) cb db Fout e slope) ∧
    (∃ I : FiniteInstallationTo g (fun x => s • height x)
      (criticalHeightReadout n h₇) Fout (cb/2) (db/4), I.K = «D».beforePulse+2 ∧ 2 ≤ I.K) ∧
    OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (chosen.block 1).grade (chosen.block 0).ε h₀ ∧
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∀ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) → ceiling 0 = tolerance →
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : L → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    (let spec := installedQuarticAmplitude_spec atlas chosen initial
        (weightInitialAllowance_pos req hmc) room positive
     let start := PhysicalIterationState.first (n:=n) (M:=M) h₀ spec.1 spec.2.1
     PhysicalIterationStandard atlas centers e widthSmall chosen.block g Fout ((e:ℝ)*slope) 0 start ∧
       h₀ ≤ finiteExitCap atlas chosen caps room positive 0 ∧
       CurrentPhysicalEllipticity g Fout ∧ start.low atlas centers e = 0 ∧
       ‖start.low atlas centers e‖ < room) ∧
    (∀ k, finiteExitCap atlas chosen caps room positive k ≤ initial k) ∧
    (∀ k : ℕ, let entry := if k = 0 then h₀ else finiteExitCap atlas chosen caps room positive k
    0 < entry ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      ∀(stage:ℕ) (state:PhysicalIterationState (n:=n) (M:=M)),
      PhysicalIterationStandard atlas centers e widthSmall chosen.block g Fout ((e:ℝ)*slope) stage state →
      state.amplitude≤h₀ →
      state.amplitude≤finiteExitCap atlas chosen caps room positive stage →
      ‖state.low atlas centers e‖≤room →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      ∀ (phase:L→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:L→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) g Fout
        installedHeight.1 slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
          B' p (fun i x=>(fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          g (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:L,Fintype.card (bank.Label o true)) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩ := installed
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,select⟩ := serve shapeOrder
  refine ⟨weightL,α,radius,hL,hα,hr,one,below,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,law,depthPaid,readerPaid,
    early,hEarly,entries⟩ := select room positive within comparison velocity
  refine ⟨chosen,prices,source,collar,rooms,quote,law,?_⟩
  intro parAt required
  obtain ⟨degrees,gap⟩ := registered_degree_schedule parAt required
  obtain ⟨slots,reserve,speeds,layout,coord,angular,inventory,ask⟩ := entries parAt degrees
  refine ⟨degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK ht costs charges upperBound hUpper
  obtain ⟨refined,back⟩ : ∃ refined : RegisteredRadialCharges,
      ∀ (k : ℕ) (slow joint eps h : ℝ), 0 < h →
        h ≤ (refined.cap atlas geometry (parAt k) slow joint eps : ℝ) →
        h ≤ (charges.cap atlas geometry (parAt k) slow joint eps : ℝ) ∧ RegisteredFlightGain (parAt k) h := by
    exact (charges.with_flight_gain parAt).imp fun _ parts => parts.2.2 atlas geometry
  have order := registered_charge_at (ask K tolerance hK ht costs) refined
  obtain ⟨taylor,hT,belowT,mesh,grid,ratio,budget,Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,
    mc,hmc,mcGeo,mcPDE,metric,respond⟩ := order upperBound hUpper
  refine ⟨mc,hmc,metric,?_⟩
  intro request req initial h₀
  obtain ⟨⟨numeric,firstRows,firstBudget⟩,minHeld,heldOne,chooseHeld⟩ := respond request req
  have firstSmall : h₀ ≤ taylor :=
    numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have spec := installedQuarticAmplitude_spec atlas chosen initial
    (weightInitialAllowance_pos req hmc) room positive
  refine ⟨numeric.1,spec.2.1,numeric.2.1,firstSmall.trans (belowT.trans (min_le_right _ _)),?_⟩
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,
    bill,hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩ := chooseHeld minHeld le_rfl
  obtain ⟨τ,hτ,tauCap,t,htime,maxA,hA,byAmp,fee,hfee,pick⟩ :=
    chooseRatio 1 zero_lt_one 1 zero_lt_one
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩ := pick (maxA/2) ⟨half_pos hA,half_lt_self hA⟩
  obtain ⟨seeds,last,hlast,narrow⟩ := windows
  obtain ⟨base,_,baseOne,_,horizontal,widths,pulse,e,_,pulseBase,ePulse,_,_,measured,run⟩ := narrow 1 zero_lt_one
  obtain ⟨doors,correction,installedHeight,firstTable,savedCap,_,starts,_,_,
    rowCost,inverseCost,rowZero,inverseZero,density⟩ := run
  obtain ⟨slow,joint,feesAtZero,schedule⟩ := density
  refine ⟨minHeld,τ,t,maxA/2,fee,η,u,?_⟩
  intro rat rp₀ rt₀ debit
  refine ⟨pl,?_⟩
  intro slope
  refine ⟨μpos,μone,widths,pulse,e,ePulse.trans (pulseBase.trans baseOne),?_⟩
  intro data₀ cols₀ trajectory
  refine ⟨doors,?_⟩
  intro Fout
  have finite : ∃ I : FiniteInstallationTo g (fun x => s • height x)
      (criticalHeightReadout n h₇) Fout (cb/2) (db/4), I.K = «D».beforePulse+2 ∧ 2 ≤ I.K := by
    obtain ⟨I,len,_,_⟩ := installedHeight.2.1
    have projected : criticalHeightReadout n h₇ ∘
        (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) = (fun x => s • height x) :=
      funext (criticalHeightReadout_graph h₇ u height s)
    rw [← projected]
    exact ⟨I,len,(show 2 ≤ «D».beforePulse+2 by omega).trans_eq len.symm⟩
  obtain ⟨I,lengthI,many⟩ := finite
  have embedded (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      dist = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal)) : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=weightInitialAllowance_pos req hmc) (guard:=room) (hg:=positive)
      (fun x => s • height x) cb db Fout e slope := by
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    obtain ⟨margin,closed⟩ := installedHeight.2.2 hdist
    exact ⟨installedHeight.1,closed,margin,⟨I,many⟩,correction⟩
  refine ⟨correction,installedHeight,embedded,⟨I,lengthI,many⟩,firstTable,
    rowCost,inverseCost,rowZero,inverseZero,
    slow,joint,feesAtZero,?_⟩
  intro ceiling ceilingPos zero
  obtain ⟨slot,inRooms,atCenters⟩ := schedule ceiling ceilingPos
  refine ⟨slot,inRooms,?_⟩
  intro centers
  obtain ⟨widthSmall,old,oldBounds,oldZero,_,successor,reference,states⟩ := atCenters centers
  obtain ⟨_,feedback⟩ := measured.2
  obtain ⟨_,extra,extraBounds,extraZero,_,_,read⟩ := feedback.2 centers
  let caps := fun k => min (old k) (extra k)
  have left (k : ℕ) : caps k ≤ old k := min_le_left _ _
  have right (k : ℕ) : caps k ≤ extra k := min_le_right _ _
  have capBounds (k : ℕ) : 0 < caps k ∧ caps k ≤ initial k :=
    ⟨lt_min (oldBounds k).1 (extraBounds k).1,(left k).trans (oldBounds k).2⟩
  have atZero : caps 0 = initial 0 := by simp only [caps,oldZero,extraZero,min_self]
  have same := installedQuarticAmplitude_initial_congr atlas chosen caps initial room positive atZero
  have oldExit := finiteExitCap_mono atlas chosen caps old room positive left
  have extraExit := finiteExitCap_mono atlas chosen caps extra room positive right
  have table : EndpointReferenceTable atlas chosen centers e Fout caps room positive := by
    intro stage amp w pos paid wp wone i k hk high y hy
    exact reference stage amp w pos (paid.trans (oldExit (stage+1))) wp wone i k hk high y hy
  obtain ⟨_,_,entered,elliptic,lowZero,lowSmall⟩ := correction centers
  have startPaid : h₀ ≤ finiteExitCap atlas chosen caps room positive 0 := by
    rw [finiteExitCap_congr_at atlas chosen caps initial room positive 0 atZero]
    exact entered.2.2.2.1
  have exits : ∀ k, finiteExitCap atlas chosen caps room positive k ≤ initial k :=
    fun k => (finiteExitCap_le_uniform atlas chosen caps room positive k).trans
      ((min_le_left _ _).trans (capBounds k).2)
  refine ⟨caps,capBounds,atZero,same,fun k hk => (left k).trans (successor k hk).1,
    table,⟨entered.1,startPaid,elliptic,lowZero,lowSmall⟩,exits,?_,?_⟩
  · intro k entry
    by_cases hk : k = 0
    · subst k
      have eq : entry = h₀ := if_pos rfl
      refine ⟨numeric.1.trans_eq eq.symm,?_⟩
      intro h hp hle
      have smallH : h ≤ h₀ := hle.trans_eq eq
      have paid := registered_row_at (firstRows h hp smallH)
      rw [feesAtZero.1,feesAtZero.2,zero]
      have actual := back 0 quote.initialSlowFee quote.initialJointFee tolerance h hp paid.1
      exact ⟨actual.1,actual.2,paid.2,firstBudget (gap 0).2.2 h hp smallH⟩
    · have eq : entry = finiteExitCap atlas chosen caps room positive k := if_neg hk
      have pos := (finiteExitCap_spec atlas chosen (fun _ => 0) ⟨1,zero_lt_one⟩ le_rfl
        caps (fun j => (capBounds j).1) room positive k).1
      refine ⟨pos.trans_eq eq.symm,?_⟩
      intro h hp hle
      have spend := (successor k hk).2 h hp ((hle.trans_eq eq).trans (oldExit k))
      have paid := registered_row_at spend.1
      have actual := back k (slow k) (joint k) (ceiling k) h hp paid.1
      exact ⟨actual.1,actual.2,paid.2,spend.2 (gap k).2.2⟩
  · intro stage state std initialPaid exit low
    have high := read stage state std initialPaid (exit.trans (extraExit stage)) low
    refine ⟨?_,states stage state std initialPaid (exit.trans (oldExit stage)) low⟩
    exact (grade stage) ▸ high

#print axioms OriginalRadialPrimaryInstallationAt.registered_stage_receipts_with_source_at

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
