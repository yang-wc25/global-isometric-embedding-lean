import CriticalEmbedding.Feedback.NormalEntryBounds
import CriticalEmbedding.Feedback.InstalledGridMean

/-! The normal displacement that corresponds to the actual finite
Taylor history. Preserve the native owner, signs, and the whole
stress right inverse when combining the coefficients. -/

noncomputable section
noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.PolarGap Installation.NativeAccelerationJets


private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 2100000



local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)


open CriticalEmbedding.Convergence.RealizedNormalMean

variable {Ω : Type*} [MeasurableSpace Ω]

def polynomialNormalDifference (N : NormalMeanChart S k F ob σ)
    (A : (z : N.domain) → PhysicalMeanCover (n:=n) N z.1 z.2 Ω)
    (P : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (C d : ℝ) (p : ℕ) (x : X) : StrongDual ℝ S :=
  ∑ j ∈ Finset.range (p+1), d^j • N.materialMeanDifference A P T C j x

theorem normal_difference_kernel (N : NormalMeanChart S k F ob σ)
    (A : (z : N.domain) → PhysicalMeanCover (n:=n) N z.1 z.2 Ω)
    (P : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (C d : ℝ) (p : ℕ)
    (z : X) (hz : z ∈ N.domain) (q : S) (hq : q ∈ (N.row z).ker) :
    polynomialNormalDifference N A P T C d p z q = 0 := by
  unfold polynomialNormalDifference
  rw [ContinuousLinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [ContinuousLinearMap.smul_apply,
    N.materialMeanDifference_kills_kernel A P T C j z hz q hq,smul_zero]

#print axioms normal_difference_kernel

theorem polynomial_normal_price (N : NormalMeanChart S k F ob σ)
    (A : (z : N.domain) → PhysicalMeanCover (n:=n) N z.1 z.2 Ω)
    (P : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (C d : ℝ) (p J : ℕ) (v : Pos)
    (fee : ℕ → ℝ)
    (priced : ∀ j ≤ p, ForcingJet (J+1) v N.domain N.domain
      (fun x => d^j • N.materialMeanDifference A P T C j x) (fee j)) :
    ForcingJet (J+1) v N.domain N.domain (polynomialNormalDifference N A P T C d p)
      (∑ j ∈ Finset.range (p+1), fee j) := by
  exact ForcingJet.sum N.openDomain Subset.rfl (Finset.range (p+1))
    (fun j x => d^j • N.materialMeanDifference A P T C j x) fee
    (fun i hi => priced i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

#print axioms polynomial_normal_price

def materialNormalBill (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (k J : ℕ) (rowFee frameFee inverseFee cutFee diffFee : ℝ) : ℝ :=
  let row := fun i : Fin k => ‖physicalNormalColumnRead stress i‖*rowFee
  let lower := (1+‖materialEntryDecode stress‖*inverseFee)⁻¹
  let force := (2:ℝ)^(J+1)*cutFee*(‖normalMeanStressReader stress‖*diffFee)
  2^(J+1)*(2^(J+1)*frameFee*1)*
    halfCoefficientJetBudget (J+1) lower (‖bilinearEntries n‖*∑ i,row i)
      (‖bilinearEntries n‖*force)


theorem place_polynomial_normal [T2Space M]
    (N : NormalMeanChart S k F ob σ)
    (A : (z : N.domain) → PhysicalMeanCover (n:=n) N z.1 z.2 Ω)
    (P : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (C d : ℝ) (p J ν : ℕ) (v : Pos)
    (chart : ob ∈ maximalAtlas IM ∞ M)
    (regular : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (nz : σ ≠ 0)
    (rowFee frameFee inverseFee cutFee : ℝ) (nn : 0 ≤ inverseFee)
    (rows : WeightedJetBound (J+1) v N.domain N.row rowFee)
    (frame : WeightedJetBound (J+1) v N.domain N.frame frameFee)
    (inverse : ∀ z ∈ N.domain, FullMetricRowJetPrice (N.metric z) ν inverseFee (N.row z))
    (cut : X → ℝ) (mask : ForcingJet (J+1) v N.domain N.domain cut cutFee)
    (outside : ∀ z ∈ N.domain, z ∉ N.support → cut z = 0)
    (fee : ℕ → ℝ)
    (priced : ∀ j ≤ p, ForcingJet (J+1) v N.domain N.domain
      (fun x => d^j • N.materialMeanDifference A P T C j x) (fee j)) :
    let w := polynomialNormalDifference N A P T C d p
    let total := ∑ j ∈ Finset.range (p+1), fee j
    let Q := N.withPrimaryDifference w cut (polynomial_normal_price N A P T C d p J v fee priced).smooth
      mask.smooth outside
    (∀ z ∈ Q.domain, ∀ x ∈ (Q.row z).ker, Q.forcing z x = 0) ∧
    ∃ source : SourcePrices Q J v,
      source.positionPrice Q = materialNormalBill N.stress k J rowFee frameFee inverseFee cutFee total ∧
      ∃ W : QuarticMeanField n M, tsupport W.field ⊆ ob.symm '' N.support ∧
        (∀ z ∈ Q.domain, W.field ∘ (ob.symm : X → M) =ᶠ[𝓝 z] Q.position) ∧
        ∀ z ∈ N.domain, ∀ u t : X,
          let q := N.stress.symm (symmetricSquareProduct X u t)
          quarticPacketComponent ob u t (linearStrain (I:=IM) σ F W.field) z +
            cut z*((N.readGlobalMeanTensor T z + w z) q) =
            cut z*quarticPacketComponent ob u t T.val z := by
  intro w total Q
  have kernel (z : X) (hz : z ∈ Q.domain) (x : S) (hx : x ∈ (Q.row z).ker) :
      Q.forcing z x = 0 := by
    change -(cut z * (w z x)) = 0
    have h : w z x = 0 := normal_difference_kernel N A P T C d p z hz x hx
    rw [h,mul_zero,neg_zero]
  obtain ⟨positive,shapes,guard,entry,cost⟩ :=
    actual_normal_nb09_fields N J ν v rowFee frameFee inverseFee nn rows frame inverse
  have paid := polynomial_normal_price N A P T C d p J v fee priced
  let src : SourcePrices Q J v :=
    normalMeanSourcePrices_of_primaryDifference N w cut paid.smooth mask.smooth outside
      _ _ cutFee total frameFee (fun i => ‖physicalNormalColumnRead N.stress i‖*rowFee)
      positive shapes guard entry mask.budget.2 paid.budget.2 cost
  obtain ⟨W,supp,germ⟩ := Q.exists_placed chart
  refine ⟨kernel,src,rfl,W,supp,germ,?_⟩
  intro z hz u t q
  have law := Q.strain chart regular nz hz (germ z hz) u t
  change quarticPacketComponent ob u t (linearStrain (I:=IM) σ F W.field) z =
    Q.forcing z q - Q.forcing z (Q.kernelPart z q) at law
  rw [law,kernel z hz _ (Q.kernelPart_mem hz q),sub_zero,ContinuousLinearMap.add_apply]
  change -(cut z * w z q) + cut z * (N.readGlobalMeanTensor T z q + w z q) = _
  have slot : N.readGlobalMeanTensor T z q = quarticPacketComponent ob u t T.val z :=
    N.readGlobalMeanTensor_slot T z u t
  rw [slot]
  ring

#print axioms place_polynomial_normal

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
