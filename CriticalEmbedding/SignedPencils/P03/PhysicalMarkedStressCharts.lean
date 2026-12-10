import CriticalEmbedding.SignedPencils.P03.MeasuredCubicErasure
import CriticalEmbedding.SignedPencils.P03.PhysicalDefinitePlanes
import CriticalEmbedding.Foundations.Phase1.StressBundleCore
import GlobalEmbedding.Paper.SymmetricSquareFinrank
import CriticalEmbedding.Stress.Phase1.FiberInterface

/-!
# The measured stress coordinates of a physical kernel patch

Represent the original symmetric tensor in an actual tangent basis. The
unordered coefficient readout has both off-diagonal contributions in its
bilinear evaluation. The two covectors in the pencil use the dual of the
same basis. Transport the full measured kernel and its normal residual
through the physical chart at the mark where they are evaluated.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Incidence CriticalEmbedding.Phase1 CriticalEmbedding.Stress
open scoped BigOperators ContDiff

section ActualTensor

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {n : ℕ}

/-- The ordered double sum represents the tensor with entries indexed by
unordered pairs. Thus the coefficient of a distinct symmetric product
is twice the corresponding matrix entry. -/
def physicalCoefficientTensor (b : Basis (Fin n) ℝ X) :
    PencilStressCoordinates n →ₗ[ℝ] SymmetricSquare X :=
  ∑ i : Fin n, ∑ j : Fin n,
    (LinearMap.proj (stressCoordinateIndex n (Sym2.mk i j)) :
      PencilStressCoordinates n →ₗ[ℝ] ℝ).smulRight (symmetricSquareProduct X (b i) (b j))

/-- Coordinates of the actual covector, evaluated on the primal basis. -/
def physicalCovectorCoordinates (b : Basis (Fin n) ℝ X) : StrongDual ℝ X ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun u := fun i => u (b i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := (b.constr ℝ u).toContinuousLinearMap
  left_inv u := by
    have he : b.constr ℝ (fun i => u (b i))=u.toLinearMap := b.ext fun i => b.constr_basis ℝ _ i
    ext x
    exact LinearMap.congr_fun he x
  right_inv u := by
    funext i
    exact b.constr_basis ℝ u i

/-- Evaluate both physical covectors on the actual tensor. The two half
terms produced by contraction give the two transposed symmetric entries. -/
theorem physicalCoefficientTensor_contraction (b : Basis (Fin n) ℝ X)
    (q : PencilStressCoordinates n) (u v : StrongDual ℝ X) :
    u (contractionKernelCovectorEval (physicalCoefficientTensor b q) v) =
      materialStress n q (physicalCovectorCoordinates b u) (physicalCovectorCoordinates b v) := by
  classical
  let A := materialStressEntries n q
  let U := physicalCovectorCoordinates b u
  let V := physicalCovectorCoordinates b v
  let L := u.toLinearMap.comp (contractionKernelQuotientMap v.toLinearMap)
  have hterm (i j : Fin n) : L (symmetricSquareProduct X (b i) (b j)) =
      (U i * V j + V i * U j)/2 := by
    change u (contractionKernelQuotientMap v.toLinearMap (symmetricSquareProduct X (b i) (b j)))=_
    simp only [contractionKernelQuotientMap_product, map_smul, map_add, smul_eq_mul, ContinuousLinearMap.coe_coe]
    change _=(u (b i)*v (b j)+v (b i)*u (b j))/2
    ring
  have hpair : L (physicalCoefficientTensor b q) =
      (materialStress n q U V + materialStress n q V U)/2 := by
    change L (physicalCoefficientTensor b q) =
      (coordinateStress n A U V+coordinateStress n A V U)/2
    simp only [physicalCoefficientTensor,LinearMap.sum_apply,LinearMap.smulRight_apply,
      LinearMap.proj_apply,map_sum,map_smul,smul_eq_mul,hterm]
    rw [coordinateStress_apply A U V,coordinateStress_apply A V U,← Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    change q (stressCoordinateIndex n (Sym2.mk i j)) * ((U i*V j+V i*U j)/2)=
      (q (stressCoordinateIndex n (Sym2.mk i j))*(U i*V j)+
       q (stressCoordinateIndex n (Sym2.mk i j))*(V i*U j))/2
    ring
  change L (physicalCoefficientTensor b q)=materialStress n q U V
  rw [hpair,materialStress_symm q V U]
  ring

theorem physicalCoefficientTensor_injective (b : Basis (Fin n) ℝ X) :
    Function.Injective (physicalCoefficientTensor b) := by
  intro q w hw
  apply materialStress_injective n
  ext u v
  let e := physicalCovectorCoordinates b
  obtain ⟨u',hu⟩ := e.surjective u
  obtain ⟨v',hv⟩ := e.surjective v
  rw [← hu,← hv]
  change materialStress n q (physicalCovectorCoordinates b u') (physicalCovectorCoordinates b v') =
    materialStress n w (physicalCovectorCoordinates b u') (physicalCovectorCoordinates b v')
  rw [← physicalCoefficientTensor_contraction,← physicalCoefficientTensor_contraction,hw]

/-- All ordered material entries are accounted for by the dimension of
the symmetric quotient. The inverse reads the matrix of the same tensor. -/
def physicalCoefficientTensorEquiv (b : Basis (Fin n) ℝ X) :
    PencilStressCoordinates n ≃ₗ[ℝ] SymmetricSquare X :=
  LinearEquiv.ofBijective (physicalCoefficientTensor b) ⟨physicalCoefficientTensor_injective b, by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [← (LinearEquiv.ofInjective _ (physicalCoefficientTensor_injective b)).finrank_eq]
    have hX : finrank ℝ X=n := by simpa using Module.finrank_eq_card_basis b
    have hS : finrank ℝ (SymmetricSquare X)=CriticalEmbedding.criticalDim n := by
      simpa only [hX,CriticalEmbedding.criticalDim] using GlobalEmbedding.Paper.symmetricSquare_finrank X
    rw [hS,← stressCoordinateCount]
    simp only [PencilStressCoordinates,Module.finrank_fin_fun]⟩

/-- Recover the measured coordinates from a real tensor and identify
every mixed reading, including the off-diagonal ones. -/
theorem measured_coefficients_physical_pair (b : Basis (Fin n) ℝ X) (q : SymmetricSquare X)
    (u v : StrongDual ℝ X) :
    materialStress n ((physicalCoefficientTensorEquiv b).symm q)
      (physicalCovectorCoordinates b u) (physicalCovectorCoordinates b v) =
      u (contractionKernelCovectorEval q v) := by
  rw [← physicalCoefficientTensor_contraction]
  change u (contractionKernelCovectorEval ((physicalCoefficientTensorEquiv b)
    ((physicalCoefficientTensorEquiv b).symm q)) v)=_
  rw [LinearEquiv.apply_symm_apply]

def physicalCovectorBasis (b : Basis (Fin n) ℝ X) : Basis (Fin n) ℝ (StrongDual ℝ X) :=
  (Pi.basisFun ℝ (Fin n)).map (physicalCovectorCoordinates b).symm

@[simp] theorem physicalCovectorBasis_read (b : Basis (Fin n) ℝ X) (u : StrongDual ℝ X) :
    (physicalCovectorBasis b).equivFun u=physicalCovectorCoordinates b u := by
  funext i
  change (physicalCovectorBasis b).repr u i=_
  simp [physicalCovectorBasis,Basis.map_repr]

theorem physical_tensor_pencilStressReading (b : Basis (Fin n) ℝ X) (q : SymmetricSquare X)
    (u v : StrongDual ℝ X) :
    pencilStressReading (physicalCovectorBasis b) ((physicalCoefficientTensorEquiv b).symm q) u v =
      u (contractionKernelCovectorEval q v) := by
  rw [pencilStressReading_apply,physicalCovectorBasis_read,physicalCovectorBasis_read]
  exact measured_coefficients_physical_pair b q u v

end ActualTensor

section HeldCoordinates

variable {X S Z W₀ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀] {n : ℕ}

/-- Use the real symmetric-square identification of the material fiber
before evaluating its coefficient coordinates. -/
def physicalStressCoordinates (b : Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    S ≃ₗ[ℝ] PencilStressCoordinates n := j.trans (physicalCoefficientTensorEquiv b).symm

def physicalMeasuredTable (b : Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (held : S →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) :
    PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ) :=
  held.comp (physicalStressCoordinates b j).symm.toLinearMap

def physicalHeldCoordinateEquiv (b : Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (held : S →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) :
    held.ker ≃ₗ[ℝ] (physicalMeasuredTable b j held).ker where
  toFun q := ⟨physicalStressCoordinates b j q.val,by
    change held ((physicalStressCoordinates b j).symm ((physicalStressCoordinates b j) q.val))=0
    rw [LinearEquiv.symm_apply_apply]; exact q.property⟩
  invFun q := ⟨(physicalStressCoordinates b j).symm q.val,q.property⟩
  left_inv q := Subtype.ext ((physicalStressCoordinates b j).symm_apply_apply q.val)
  right_inv q := Subtype.ext ((physicalStressCoordinates b j).apply_symm_apply q.val)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- The smooth kernel frame in the pre-existing chart is converted by
the physical coefficient coordinates on the same ambient model. -/
def markedStressFrame (b : Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (s : S ≃L[ℝ] W₀) (J : Z →L[ℝ] W₀) : Z →L[ℝ] PencilStressCoordinates n :=
  (physicalStressCoordinates b j).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (s.symm.toContinuousLinearMap.comp J)

theorem markedStressFrame_apply (b : Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (s : S ≃L[ℝ] W₀) (J : Z →L[ℝ] W₀) (held : S →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (eW : Z ≃L[ℝ] held.ker) (heW : ∀ w, s ((eW w).val)=J w) (z : Z) :
    markedStressFrame b j s J z=(physicalHeldCoordinateEquiv b j held (eW z)).val := by
  change physicalStressCoordinates b j (s.symm (J z))=physicalStressCoordinates b j (eW z).val
  rw [← heW z,s.symm_apply_apply]

theorem markedStressFrame_kernel (b : Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (s : S ≃L[ℝ] W₀) (J : Z →L[ℝ] W₀) (held : S →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (eW : Z ≃L[ℝ] held.ker) (heW : ∀ w, s ((eW w).val)=J w) :
    (markedStressFrame b j s J).range=(physicalMeasuredTable b j held).ker ∧
      Function.Injective (markedStressFrame b j s J) := by
  let E := physicalHeldCoordinateEquiv b j held
  have he := markedStressFrame_apply b j s J held eW heW
  constructor
  · ext t
    constructor
    · rintro ⟨z,rfl⟩
      change markedStressFrame b j s J z ∈ (physicalMeasuredTable b j held).ker
      rw [he]
      exact (E (eW z)).property
    · intro ht
      let q : (physicalMeasuredTable b j held).ker := ⟨t,ht⟩
      obtain ⟨w,hw⟩ := E.surjective q
      obtain ⟨z,hz⟩ := eW.surjective w
      exact ⟨z,(he z).trans (congrArg Subtype.val ((congrArg E hz).trans hw))⟩
  · intro z w h
    apply eW.injective
    apply E.injective
    exact Subtype.ext ((he z).symm.trans (h.trans (he w)))

/-- The automatically recovered measured frame identifies the anchored
kernel with the original held fiber by exactly the chart equivalence. -/
theorem markedStressFrame_equiv (b : Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (s : S ≃L[ℝ] W₀) (J : Z →L[ℝ] W₀) (held : S →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (eW : Z ≃L[ℝ] held.ker) (heW : ∀ w, s ((eW w).val)=J w) :
    let h := markedStressFrame_kernel b j s J held eW heW
    measuredStressCoefficientFrame (physicalMeasuredTable b j held) (markedStressFrame b j s J) h.1 h.2 =
      eW.toLinearEquiv.trans (physicalHeldCoordinateEquiv b j held) := by
  apply LinearEquiv.ext
  intro z
  apply Subtype.ext
  exact markedStressFrame_apply b j s J held eW heW z

/-- All material entries of the smoothly held forms on a patch are the
actual contracted tensors of its original physical held kernel. -/
theorem markedStressFrame_tensor_reading (b : Basis (Fin n) ℝ X) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (s : S ≃L[ℝ] W₀) (J : Z →L[ℝ] W₀) (held : S →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (eW : Z ≃L[ℝ] held.ker) (heW : ∀ w, s ((eW w).val)=J w)
    (w : Z) (u v : StrongDual ℝ X) :
    measuredStressMaterialOperator (markedStressFrame b j s J)
      (physicalCovectorCoordinates b).toContinuousLinearEquiv.toContinuousLinearMap w u v =
      u (contractionKernelCovectorEval (j (eW w).val) v) := by
  rw [measuredStressMaterialOperator_apply,markedStressFrame_apply b j s J held eW heW w]
  exact measured_coefficients_physical_pair b (j (eW w).val) u v

end HeldCoordinates

section Trivialization

open GlobalEmbedding.Paper.SymmetricSquareNorms Bundle Manifold
open scoped TensorProduct

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E W₀ Z T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {n : ℕ}

/-- The conversion after trivializing the symmetric square uses one
constant linear operator throughout the original chart. -/
def modelMarkedStressFrame (b : Basis (Fin n) ℝ E) (L : SymmetricSquare E ≃L[ℝ] W₀)
    (J : Z →L[ℝ] W₀) : Z →L[ℝ] PencilStressCoordinates n :=
  (physicalCoefficientTensorEquiv b).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (L.symm.toContinuousLinearMap.comp J)

theorem modelMarkedStressFrame_smooth (b : Basis (Fin n) ℝ E) (L : SymmetricSquare E ≃L[ℝ] W₀)
    (J : T → Z →L[ℝ] W₀) (U : Set T) (hJ : ContDiffOn ℝ ∞ J U) :
    ContDiffOn ℝ ∞ (fun t => modelMarkedStressFrame b L (J t)) U :=
  contDiffOn_const.clm_comp (contDiffOn_const.clm_comp hJ)

/-- The material coefficient tensor commutes with the prescribed
trivialization on the entire fiber, by its action on the two factors
of each symmetric product. -/
theorem chart_naturality_physicalCoefficientTensor
    {X S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (b : Basis (Fin n) ℝ E) (t : X ≃L[ℝ] E) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (s : S ≃L[ℝ] W₀) (L : SymmetricSquare E ≃L[ℝ] W₀)
    (hs : ∀ x y, s (j.symm (symmetricSquareProduct X x y))=
      L (symmetricSquareProduct E (t x) (t y))) (q : PencilStressCoordinates n) :
    s (j.symm (physicalCoefficientTensor (b.map t.symm.toLinearEquiv) q))=
      L (physicalCoefficientTensor b q) := by
  classical
  simp only [physicalCoefficientTensor,LinearMap.sum_apply,LinearMap.smulRight_apply,
    map_sum,map_smul,hs,Basis.map_apply,ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.apply_symm_apply]

theorem chart_markedStressFrame_eq_model
    {X S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (b : Basis (Fin n) ℝ E) (t : X ≃L[ℝ] E) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (s : S ≃L[ℝ] W₀) (L : SymmetricSquare E ≃L[ℝ] W₀)
    (hs : ∀ x y, s (j.symm (symmetricSquareProduct X x y))=L (symmetricSquareProduct E (t x) (t y)))
    (J : Z →L[ℝ] W₀) :
    markedStressFrame (b.map t.symm.toLinearEquiv) j s J=modelMarkedStressFrame b L J := by
  let b' := b.map t.symm.toLinearEquiv
  apply ContinuousLinearMap.ext
  intro z
  let q := (physicalCoefficientTensorEquiv b').symm (j (s.symm (J z)))
  change q=(physicalCoefficientTensorEquiv b).symm (L.symm (J z))
  apply (physicalCoefficientTensorEquiv b).injective
  rw [LinearEquiv.apply_symm_apply]
  apply L.injective
  rw [L.apply_symm_apply]
  have hn := chart_naturality_physicalCoefficientTensor b t j s L hs q
  change s (j.symm ((physicalCoefficientTensorEquiv b') q))=
    L ((physicalCoefficientTensorEquiv b) q) at hn
  rw [show (physicalCoefficientTensorEquiv b') q=j (s.symm (J z)) from
    (physicalCoefficientTensorEquiv b').apply_symm_apply _, j.symm_apply_apply,s.apply_symm_apply] at hn
  exact hn.symm

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance pmscStressFiberNorm (x : M) : NormedAddCommGroup ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance pmscStressFiberSpace (x : M) : NormedSpace ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance pmscStressFiberFinDim (x : M) : FiniteDimensional ℝ ((stressBundleCore I M).Fiber x) :=
  Module.Finite.equiv (stressFiberEquiv I M x).symm

private local instance pmscTangentFiberNorm (x : M) : NormedAddCommGroup ((tangentBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup E)

private local instance pmscTangentFiberSpace (x : M) : NormedSpace ℝ ((tangentBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ E)

private local instance pmscTangentFiberFinDim (x : M) : FiniteDimensional ℝ ((tangentBundleCore I M).Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

/-- For the original stress bundle the action on both factors follows
from the tangent and stress local trivializations of the same chart. -/
theorem actual_tangent_chart_markedStressFrame
    (b : Basis (Fin n) ℝ E) (L : SymmetricSquare E ≃L[ℝ] W₀)
    (i : atlas H M) (x : M) (hx : x∈(tangentBundleCore I M).baseSet i) (J : Z →L[ℝ] W₀) :
    let t := ((tangentBundleCore I M).localTriv i).continuousLinearEquivAt ℝ x hx
    let s := (((stressBundleCore I M).localTriv i).continuousLinearEquivAt ℝ x hx).trans L
    markedStressFrame (b.map t.symm.toLinearEquiv) (stressFiberEquiv I M x) s J =
      modelMarkedStressFrame b L J := by
  apply chart_markedStressFrame_eq_model
  intro v w
  apply congrArg L
  exact stressBundleCore_localTriv_product I M i x v w

end Trivialization

section Residual

variable {X Y Mark ι W₀ Z F : Type*} {n : ℕ}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S N : Y → Type*} [∀ y, NormedAddCommGroup (S y)] [∀ y, NormedSpace ℝ (S y)]
    [∀ y, FiniteDimensional ℝ (S y)] [∀ y, NormedAddCommGroup (N y)] [∀ y, NormedSpace ℝ (N y)]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]

/-- The two sides both evaluate the original held row. First trivialize
the full stress fiber, then use the already existing kernel chart. -/
def chartRestrictedRows (z : Mark) (slow : Mark → Y)
    (row : (p : Mark) → ι → S (slow p) →ₗ[ℝ] ℝ)
    (s : S (slow z) ≃L[ℝ] W₀) (J : Z →L[ℝ] W₀) (i : ι) : Z →L[ℝ] ℝ :=
  ((row z i).toContinuousLinearMap.comp s.symm.toContinuousLinearMap).comp J

theorem chartRestrictedRows_apply (z : Mark) (slow : Mark → Y)
    (held : (p : Mark) → S (slow p) →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (row : (p : Mark) → ι → S (slow p) →ₗ[ℝ] ℝ)
    (s : S (slow z) ≃L[ℝ] W₀) (J : Z →L[ℝ] W₀) (eW : Z ≃L[ℝ] (held z).ker)
    (heW : ∀ w, s ((eW w).val)=J w) (i : ι) (w : Z) :
    chartRestrictedRows z slow row s J i w=row z i (eW w).val := by
  change row z i (s.symm (J w))=_
  rw [← heW,s.symm_apply_apply]

def physicalMarkedCompression (z : Mark) (slow : Mark → Y)
    (row : (p : Mark) → ι → S (slow p) →ₗ[ℝ] ℝ)
    (A : (y : Y) → ι → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] N y)
    (angle : Mark → ι → Real.Angle) (r : ι → Real.Angle → EuclideanSpace ℝ (Fin 4))
    (s : S (slow z) ≃L[ℝ] W₀) (J : Z →L[ℝ] W₀) (eN : N (slow z) ≃L[ℝ] F) :
    Z →L[ℝ] F :=
  ∑ i, (chartRestrictedRows z slow row s J i).smulRight (eN (A (slow z) i (r i (angle z i))))

theorem physicalMarkedCompression_apply (z : Mark) (slow : Mark → Y)
    (held : (p : Mark) → S (slow p) →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (row : (p : Mark) → ι → S (slow p) →ₗ[ℝ] ℝ)
    (A : (y : Y) → ι → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] N y)
    (angle : Mark → ι → Real.Angle) (r : ι → Real.Angle → EuclideanSpace ℝ (Fin 4))
    (s : S (slow z) ≃L[ℝ] W₀) (J : Z →L[ℝ] W₀) (eW : Z ≃L[ℝ] (held z).ker)
    (heW : ∀ w, s ((eW w).val)=J w) (eN : N (slow z) ≃L[ℝ] F) (w : Z) :
    physicalMarkedCompression z slow row A angle r s J eN w=
      eN (Stress.Phase1.compression slow held row A angle r z (eW w)) := by
  simp only [physicalMarkedCompression,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    Stress.Phase1.compression_apply,map_sum,map_smul,chartRestrictedRows_apply z slow held row s J eW heW]

def physicalHeldFormEquiv (z : Mark) (slow : Mark → Y)
    (held : (p : Mark) → S (slow p) →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (b : Basis (Fin n) ℝ X) (j : S (slow z) ≃ₗ[ℝ] SymmetricSquare X) :
    (held z).ker ≃ₗ[ℝ] measuredHeldForms (physicalCovectorBasis b) (physicalMeasuredTable b j (held z)) :=
  (physicalHeldCoordinateEquiv b j (held z)).trans
    (measuredHeldEquiv (physicalCovectorBasis b) (physicalMeasuredTable b j (held z)))

/-- Transport the exact chart compression in coefficient coordinates.
This identifies its residual on measured *forms*, its complete signed
kernel, and the two covector readings of each underlying tensor. -/
theorem physicalMarkedStress_residual_and_signedKernel
    (z : Mark) (slow : Mark → Y)
    (held : (p : Mark) → S (slow p) →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (row : (p : Mark) → ι → S (slow p) →ₗ[ℝ] ℝ)
    (A : (y : Y) → ι → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] N y)
    (angle : Mark → ι → Real.Angle) (r : ι → Real.Angle → EuclideanSpace ℝ (Fin 4))
    (s : S (slow z) ≃L[ℝ] W₀) (J : Z →L[ℝ] W₀) (eW : Z ≃L[ℝ] (held z).ker)
    (heW : ∀ w, s ((eW w).val)=J w) (eN : N (slow z) ≃L[ℝ] F)
    (b : Basis (Fin n) ℝ X) (j : S (slow z) ≃ₗ[ℝ] SymmetricSquare X) :
    let B := physicalMeasuredTable b j (held z)
    let frame := markedStressFrame b j s J
    let h := markedStressFrame_kernel b j s J (held z) eW heW
    let e := measuredStressCoefficientFrame B frame h.1 h.2
    let C := physicalMarkedCompression z slow row A angle r s J eN
    let D := C.toLinearMap.comp e.symm.toLinearMap
    let R := measuredHeldResidual (physicalCovectorBasis b) B D
    let g := physicalHeldFormEquiv z slow held b j
    (∀ w : (held z).ker, R (g w)=eN (Stress.Phase1.compression slow held row A angle r z w)) ∧
      (Stress.Phase1.signedKernel slow held row A angle r z).map g.toLinearMap=R.ker ∧
      ∀ (w : (held z).ker) (u v : StrongDual ℝ X),
        (g w : LinearMap.BilinForm ℝ (StrongDual ℝ X)) u v=u (contractionKernelCovectorEval (j w.val) v) := by
  intro B frame h e C D R g
  let a := physicalHeldCoordinateEquiv b j (held z)
  let f := measuredHeldEquiv (physicalCovectorBasis b) B
  have he (t : Z) : e t=a (eW t) := Subtype.ext (markedStressFrame_apply b j s J (held z) eW heW t)
  have hr (w : (held z).ker) : R (g w)=eN (Stress.Phase1.compression slow held row A angle r z w) := by
    let t := eW.symm w
    have ht : eW t=w := eW.apply_symm_apply w
    have hback : e.symm (a w)=t := by rw [← ht, ← he,e.symm_apply_apply]
    change C (e.symm (f.symm (f (a w))))=_
    rw [f.symm_apply_apply,hback]
    exact (physicalMarkedCompression_apply z slow held row A angle r s J eW heW eN t).trans
      (congrArg (fun q => eN (Stress.Phase1.compression slow held row A angle r z q)) ht)
  refine ⟨hr,?_,?_⟩
  · ext q
    constructor
    · rintro ⟨w,hw,rfl⟩
      change R (g w)=0
      rw [hr,show Stress.Phase1.compression slow held row A angle r z w=0 from hw,map_zero]
    · intro hq
      let w := g.symm q
      have hw : g w=q := g.apply_symm_apply q
      refine ⟨w,?_,hw⟩
      apply eN.injective
      rw [← hr,hw,map_zero]
      exact hq
  · intro w u v
    exact physical_tensor_pencilStressReading b (j w.val) u v

/-- Evaluate the value and the second reading of the *same* slow
coefficient family. The linear normal chart agrees with the specified
normal projection on every physical normal vector, as in the spray
kernel patch. This gives equality of maps of the original raw variable. -/
theorem physicalMarkedCompression_and_second {Q Ambient : Type*}
    [NormedAddCommGroup Ambient] [NormedSpace ℝ Ambient]
    (z : Mark) (slow : Mark → Y) (row : (p : Mark) → ι → S (slow p) →ₗ[ℝ] ℝ)
    (A : Q → (y : Y) → ι → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] N y)
    (angle : Mark → ι → Real.Angle) (r r₁ : ι → Real.Angle → EuclideanSpace ℝ (Fin 4))
    (s : S (slow z) ≃L[ℝ] W₀) (J : Z →L[ℝ] W₀) (eN : N (slow z) ≃L[ℝ] F)
    (inc : N (slow z) →ₗ[ℝ] Ambient) (ν : Ambient →L[ℝ] F) (hν : ∀ y, ν (inc y)=eN y) :
    (fun q : Q => (∑ i, (chartRestrictedRows z slow row s J i).smulRight
        (ν (inc (A q (slow z) i (r i (angle z i))))),
      fun i => ν (inc (A q (slow z) i (r₁ i (angle z i)))))) =
    fun q => (physicalMarkedCompression z slow row (A q) angle r s J eN,
      fun i => eN (A q (slow z) i (r₁ i (angle z i)))) := by
  funext q
  simp only [physicalMarkedCompression,hν]

end Residual

section Graph

variable {Z F S H : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup S] [Module ℝ S] [AddCommGroup H] [Module ℝ H]

/-- The actual kernel graph in the spray has exactly the same physical
image in bilinear forms as the signed kernel, through the genuine held
chart and measured stress equivalences. No independent graph is elected. -/
theorem markedStressKernelGraph_transport (anchor : Z →L[ℝ] F) (ha : Function.Surjective anchor)
    (C : Z →L[ℝ] F)
    (hblock : (supportedKernelRightBlock (supportedRankKernelChartOperator anchor ha C)).IsInvertible)
    (eW : Z ≃ₗ[ℝ] S) (g : S ≃ₗ[ℝ] H) (K : Submodule ℝ S)
    (hK : ((supportedKernelParametrization anchor ha C).range).map eW.toLinearMap=K) :
    C.ker.map (eW.trans g).toLinearMap=K.map g.toLinearMap ∧
      ((supportedKernelParametrization anchor ha C).range).map (eW.trans g).toLinearMap=K.map g.toLinearMap := by
  have h : ((supportedKernelParametrization anchor ha C).range).map (eW.trans g).toLinearMap=K.map g.toLinearMap := by
    rw [← hK,← Submodule.map_comp]; rfl
  obtain ⟨a,ha'⟩ := hblock
  exact ⟨by simpa only [supportedKernelParametrization_range anchor ha C a ha'.symm] using h,h⟩

/-- The physical spray orders the same vertical rows by the explicit
quadratic count. After this equality, their coordinate functions and
their kernels transport by dependent substitution. -/
theorem measured_vertical_count_eq_physical {n : ℕ} (hn : fixedDimensionThreshold ≤ n) (hn₂ : 2≤n) :
    verticalSlotCount n=(n-2)*(n-1)/2 := by
  have h := (fixedDimensionNumerics hn).exactTarget
  have hcd : criticalDim n = n * (n + 1) / 2 := rfl
  have hid : 2 * (2 * n - 1) + (n - 2) * (n - 1) = n * (n + 1) := by
    zify [show 1 ≤ 2 * n by omega, show 1 ≤ n by omega, hn₂]; ring
  have hev : 2 ∣ (n - 2) * (n - 1) := by
    rcases Nat.even_or_odd (n - 2) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (n - 1), by rw [hk]; ring⟩
    · refine ⟨(n - 2) * (k + 1), ?_⟩
      have h1 : n - 1 = 2 * (k + 1) := by omega
      rw [h1]; ring
  rcases hev with ⟨m, hm⟩
  have hdiv : n * (n + 1) / 2 = (2 * n - 1) + m := by
    rw [← hid, hm, show 2 * (2 * n - 1) + 2 * m = 2 * ((2 * n - 1) + m) by ring]
    exact Nat.mul_div_right _ (by decide)
  have hm2 : (n - 2) * (n - 1) / 2 = m := by
    rw [hm]; exact Nat.mul_div_right _ (by decide)
  omega

end Graph

end CriticalEmbedding.SignedPencils.P03
