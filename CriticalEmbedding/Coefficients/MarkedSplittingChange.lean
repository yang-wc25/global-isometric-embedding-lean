import CriticalEmbedding.Coefficients.MarkedNormalFrameReading
import CriticalEmbedding.Coefficients.ResidualChartTransition

/-!
# Coordinate change of the actual marked normal

Two readings may choose unrelated complementary subspaces in their
equation spaces. A change of equation frame descends to the true
quotient by the mark derivative. In the two fixed residual complements
it is given by applying the equation change and then projecting. The
same operation acts on the integral determinant coefficient and on the
derivative in the original parameter charts.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.MarkedSplittingChange

open Function Filter Module Set IncidenceOrientation ResidualMarkedSplitting MarkedNormalFrameReading
open FlagStarRows.ClosedIncidence ResidualChartTransition
open scoped Classical Topology ContDiff

variable {Z Y Z' Y' : Type}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [FiniteDimensional ℝ Z']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [FiniteDimensional ℝ Y']
  (T : Y →L[ℝ] Z) (B : Z →L[ℝ] Y) (inv : Bijective (T.comp B))
  (T' : Y' →L[ℝ] Z') (B' : Z' →L[ℝ] Y') (inv' : Bijective (T'.comp B'))
  (t : Z ≃L[ℝ] Z') (d : Y ≃L[ℝ] Y')
  (comm : ∀ z,d (B z)=B' (t z))

include comm in
theorem inverse_commutes (z : Z') : d.symm (B' z)=B (t.symm z) := by
  apply d.injective
  rw [d.apply_symm_apply,comm,t.apply_symm_apply]

include comm in
/-- Both sides are defined for every vector of the equation space,
independently of its choice of representative modulo marked columns. -/
theorem same_projection (y : Y) :
    normalComponent T' B' inv' (d y)=normalComponent T' B' inv' (d (normalComponent T B inv y).val) := by
  obtain ⟨v,hv⟩ := normalComponent_decompose T B inv y
  change B v=y-(normalComponent T B inv y).val at hv
  apply sub_eq_zero.mp
  rw [← map_sub,← map_sub,← hv,comm,normalComponent_B]

def normalMap : T.ker →L[ℝ] T'.ker :=
  (normalComponent T' B' inv').comp (d.toContinuousLinearMap.comp T.ker.subtypeL)

/-- The exact isomorphism between the two chosen complements. -/
def normalChange : T.ker ≃L[ℝ] T'.ker :=
  { toLinearEquiv :=
      { toLinearMap := (normalMap T T' B' inv' d).toLinearMap
        invFun := normalMap T' T B inv d.symm
        left_inv := by
          intro x
          change normalComponent T B inv (d.symm (normalComponent T' B' inv' (d x.val)).val)=x
          rw [← same_projection T' B' inv' T B inv t.symm d.symm (inverse_commutes B B' t d comm),
            d.symm_apply_apply,normalComponent_kernel]
        right_inv := by
          intro x
          change normalComponent T' B' inv' (d (normalComponent T B inv (d.symm x.val)).val)=x
          rw [← same_projection T B inv T' B' inv' t d comm,d.apply_symm_apply,normalComponent_kernel] }
    continuous_toFun := (normalMap T T' B' inv' d).continuous
    continuous_invFun := (normalMap T' T B inv d.symm).continuous }

local notation "Dq" => normalChange T B inv T' B' inv' t d comm

theorem normalChange_projection (y : Y) :
    Dq (normalComponent T B inv y)=normalComponent T' B' inv' (d y) :=
  (same_projection T B inv T' B' inv' t d comm y).symm

theorem quotient_commutes (y : Y) :
    Dq (trueQuotient T B inv (B.toLinearMap.range.mkQ y))=
      trueQuotient T' B' inv' (B'.toLinearMap.range.mkQ (d y)) :=
  normalChange_projection T B inv T' B' inv' t d comm y

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- An arbitrary lift of each prescribed residual basis vector
produces the same determinant. The top-right block records its actual
mark components. -/
theorem lifted_frame_sign (z : Basis ι ℝ Z) (q : Basis κ ℝ T.ker) (u : Basis (ι⊕κ) ℝ Y)
    (left : ∀ i,u (.inl i)=B (z i)) (right : ∀ j,normalComponent T B inv (u (.inr j))=q j) :
    basisSign (libraryFrame T B inv z q) u=1 := by
  let a := libraryFrame T B inv z q
  let C : Matrix ι κ ℝ := Matrix.of fun i j => a.repr (u (.inr j)) (.inl i)
  have eq : a.toMatrix u=Matrix.fromBlocks 1 C 0 1 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · change a.repr (u (.inl j)) (.inl i)=_
      rw [left,← library_inl T B inv z q j]
      simp [a,Basis.repr_self,Finsupp.single_apply,Matrix.fromBlocks_apply₁₁,Matrix.one_apply,eq_comm]
    · rfl
    · change a.repr (u (.inl j)) (.inr i)=_
      rw [left,← library_inl T B inv z q j]
      simp [a,Basis.repr_self,Finsupp.single_apply,Matrix.fromBlocks_apply₂₁]
    · change (libraryFrame T B inv z q).repr (u (.inr j)) (.inr i)=_
      rw [same_normal_coordinates,right]
      simp [Basis.repr_self,Finsupp.single_apply,Matrix.fromBlocks_apply₂₂,Matrix.one_apply,eq_comm]
  change basisSign a u = 1
  rw [MarkedNormalFrameReading.basisSign_sum_matrix,eq,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one,Matrix.det_one,one_mul,IncidenceOrientation.sign_one]

theorem read_lifted (z : Basis ι ℝ Z) (q : Basis κ ℝ T.ker) (u : Basis (ι⊕κ) ℝ Y)
    (left : ∀ i,u (.inl i)=B (z i)) (right : ∀ j,normalComponent T B inv (u (.inr j))=q j)
    (f : RelativeLattice ι κ Z Y) :
    (determinant T B inv z q f).val q=f.val (z,u) := by
  let a := libraryFrame T B inv z q
  let b := visible T B inv z q
  have v := f.property (z,a) (z,b)
  have w := f.property (z,a) (z,u)
  have sig := lifted_frame_sign T B inv z q u left right
  simp only [a,b,relativeSign,basisSign_self,adapted_transition,one_mul] at v
  simp only [a,relativeSign,basisSign_self,sig,one_mul] at w
  exact (read_visible T B inv z q f).trans (v.trans w.symm)

/-- Covariance for completely independent choices of both residual
complements, both mark frames and both normal frames. -/
theorem determinant_natural (z : Basis ι ℝ Z) (z' : Basis ι ℝ Z')
    (q : Basis κ ℝ T.ker) (q' : Basis κ ℝ T'.ker) (f : RelativeLattice ι κ Z Y) :
    transport (Dq).toLinearEquiv (determinant T B inv z q f)=
      determinant T' B' inv' z' q' (relativeTransport t.toLinearEquiv d.toLinearEquiv f) := by
  let zr := z.map t.toLinearEquiv
  let qr := q.map (Dq).toLinearEquiv
  let u := visible T B inv z q
  let ur := u.map d.toLinearEquiv
  have left (i : ι) : ur (.inl i)=B' (zr i) := by
    change d (visible T B inv z q (.inl i))=B' (t (z i))
    rw [visible_inl,comm]
  have right (i : κ) : normalComponent T' B' inv' (ur (.inr i))=qr i := by
    change normalComponent T' B' inv' (d (visible T B inv z q (.inr i)))=Dq (q i)
    rw [visible_inr] <;> rfl
  have identZ : zr.map t.symm.toLinearEquiv=z :=
    DFunLike.ext _ _ fun j => t.symm_apply_apply (z j)
  have identY : ur.map d.symm.toLinearEquiv=u :=
    DFunLike.ext _ _ fun j => d.symm_apply_apply (u j)
  have identQ : qr.map (Dq).symm.toLinearEquiv=q :=
    DFunLike.ext _ _ fun j => (Dq).symm_apply_apply (q j)
  apply (evaluate basisSign qr basisSign_self basisSign_comp).injective
  change (determinant T B inv z q f).val (qr.map (Dq).symm.toLinearEquiv)=_
  rw [identQ,read_visible,determinant_independent T' B' inv' z' zr q' qr]
  change f.val (z,u)=(determinant T' B' inv' zr qr _).val qr
  rw [read_lifted T' B' inv' zr qr ur left right]
  change f.val (z,u)=f.val (zr.map t.symm.toLinearEquiv,ur.map d.symm.toLinearEquiv)
  rw [identZ,identY]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem parameter_residual_change (F : P → T.ker) (F' : P → T'.ker) (a : P)
    (A : P →L[ℝ] Y) (A' : P →L[ℝ] Y') (acomm : ∀ v,d (A v)=A' v)
    (formula : ∀ v,trueQuotient T B inv (B.toLinearMap.range.mkQ (A v))=fderiv ℝ F a v)
    (formula' : ∀ v,trueQuotient T' B' inv' (B'.toLinearMap.range.mkQ (A' v))=fderiv ℝ F' a v)
    (v : P) : Dq (fderiv ℝ F a v)=fderiv ℝ F' a v := by
  rw [← formula,← formula',← acomm,quotient_commutes]

section ResidualCharts

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {F : P → V} {F' : P → W} {a : P} {O O' : Set P}
  (H : ResidualCoordinates F a O) (J : ResidualCoordinates F' a O')

/-- Differentiating the actual second chart coordinate on the source
gives the full derivative of its residual function. -/
theorem chart_derivative (v : P) : (fderiv ℝ H.chart a v).2=fderiv ℝ F a v := by
  have hc := (H.to_smooth.contDiffAt (H.chart.open_source.mem_nhds H.center)).differentiableAt (by simp)
  have h := (ContinuousLinearMap.snd ℝ (ResidualHomologyPatch.Tangent F a) V).hasFDerivAt.comp a hc.hasFDerivAt
  have eqn : HasFDerivAt F ((ContinuousLinearMap.snd ℝ (ResidualHomologyPatch.Tangent F a) V).comp
      (fderiv ℝ H.chart a)) a := h.congr_of_eventuallyEq (by filter_upwards with x; exact (H.normal_coordinate x).symm)
  exact (DFunLike.congr_fun eqn.fderiv v).symm

theorem chart_inverse_derivative (v : ResidualChartTransition.Product F a) :
    fderiv ℝ H.chart a (fderiv ℝ H.chart.symm 0 v)=v := by
  have fromChart := (H.from_smooth.contDiffAt (H.chart.open_target.mem_nhds (target_origin H))).differentiableAt (by simp)
  have dest := (H.to_smooth.contDiffAt (H.chart.open_source.mem_nhds H.center)).differentiableAt (by simp)
  have corrected : HasFDerivAt H.chart (fderiv ℝ H.chart a) (H.chart.symm 0) := by
    rw [inverse_origin]
    exact dest.hasFDerivAt
  have eqn := corrected.comp 0 fromChart.hasFDerivAt
  have same : (H.chart ∘ H.chart.symm) =ᶠ[𝓝 (0 : ResidualChartTransition.Product F a)] id := by
    filter_upwards [H.chart.open_target.mem_nhds (target_origin H)] with x hx
    exact H.chart.right_inv hx
  exact DFunLike.congr_fun (eqn.unique ((hasFDerivAt_id 0).congr_of_eventuallyEq same)) v

/-- An algebraic residual comparison which intertwines the derivatives
of the actual parameter equations equals the derivative of the genuine
disk-to-disk transition, in every normal direction. -/
theorem normalEquiv_eq (same : SameZero F F' a) (D : V ≃L[ℝ] W)
    (der : ∀ v,D (fderiv ℝ F a v)=fderiv ℝ F' a v) : normalEquiv H J same=D := by
  ext v
  let u : ResidualChartTransition.Product F a := (0,v)
  let p := fderiv ℝ H.chart.symm 0 u
  have fromChart := (H.from_smooth.contDiffAt (H.chart.open_target.mem_nhds (target_origin H))).differentiableAt (by simp)
  have dest := (J.to_smooth.contDiffAt (J.chart.open_source.mem_nhds J.center)).differentiableAt (by simp)
  have corrected : HasFDerivAt J.chart (fderiv ℝ J.chart a) (H.chart.symm 0) := by
    rw [inverse_origin]
    exact dest.hasFDerivAt
  have total := DFunLike.congr_fun (corrected.comp 0 fromChart.hasFDerivAt).fderiv u
  have h1 : fderiv ℝ F a p=v := (chart_derivative H p).symm.trans
    (congrArg Prod.snd (chart_inverse_derivative H u))
  have h2 : (normalEquiv H J same) v=fderiv ℝ F' a p := by
    change (fderiv ℝ (J.chart ∘ H.chart.symm) 0 u).2=_
    exact (congrArg Prod.snd total).trans (chart_derivative J p)
  exact h2.trans ((der p).symm.trans (congrArg D h1))

end ResidualCharts

#print axioms quotient_commutes
#print axioms determinant_natural
#print axioms normalEquiv_eq

end CriticalEmbedding.Coefficients.MarkedSplittingChange
