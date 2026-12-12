import CriticalEmbedding.Coefficients.NativeMovingSchurReadings

/-! # Charts for the moving ordered Schur incidence

The full material input enters before the zero equations are projected.
A witness is retained during the rank computation, then removed using
compactness of the product of unit matrix spheres.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology
open scoped Matrix.Norms.Elementwise

section Projection

variable {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {G r : ℕ}

private theorem cancelWitnessCost {m w c k n : ℕ}
    (total : m+k=n+w) (rank : w+c≤k) : m+c≤n := by omega

/-- Apply the actual-rank zero chart upstairs at each normalized
witness above the center. Compact projection pays exactly for the
matrix witness coordinates introduced upstairs. -/
private theorem project_registered_witnesses (s : Z) (V : Set Z) (openV : IsOpen V) (hs : s∈V)
    (F : Z × SchurNormalArray G r → Y)
    (sm : ContDiffOn ℝ ∞ F (V ×ˢ univ)) (cost : ℕ)
    (rank : ∀ Λ∈normalizedSchurWitnesses G r,G*r*r+cost≤finrank ℝ (fderiv ℝ F (s,Λ)).range) :
    ∃ (N : Set Z) (A : Type) (_ : Countable A) (m : A → ℕ)
      (U : ∀ i,Set (RealChartSpace (m i))) (γ : ∀ i,RealChartSpace (m i) → Z),
      IsOpen N ∧ s∈N ∧ N⊆V ∧ (∀ i,IsOpen (U i) ∧ ContDiffOn ℝ ∞ (γ i) (U i) ∧ m i+cost≤finrank ℝ Z) ∧
        ∀ x∈N,(∃ Λ∈normalizedSchurWitnesses G r,F (x,Λ)=0) → x∈⋃ i,γ i '' U i := by
  let H := SchurNormalArray G r
  have domain : IsOpen (V ×ˢ (univ : Set H)) := openV.prod isOpen_univ
  have localChart (Λ : H) (hΛ : Λ∈normalizedSchurWitnesses G r) (zero : F (s,Λ)=0) :
      ∃ (N : Set (Z×H)) (m : ℕ) (U : Set (RealChartSpace m)) (γ : RealChartSpace m → Z×H),
        IsOpen N ∧ (s,Λ)∈N ∧ IsOpen U ∧ ContDiffOn ℝ ∞ γ U ∧ m+cost≤finrank ℝ Z ∧
          N∩F ⁻¹' {0}⊆γ '' U := by
    obtain ⟨N,m,U,γ,op,hN,_,hU,smγ,hm,hit,_⟩ := exists_actual_rank_zero_chart
      (V ×ˢ (univ : Set H)) domain F sm (s,Λ) ⟨hs,mem_univ _⟩ zero
    have hmtrx : finrank ℝ (Matrix (Fin r) (Fin r) ℝ) = r*r := by
      simpa only [Fintype.card_fin,Module.finrank_self,Nat.mul_one] using
        (Module.finrank_matrix (R := ℝ) (M := ℝ) (Fin r) (Fin r))
    have hH : finrank ℝ H = G*r*r := by
      calc
        _ = ∑ _ : Fin G, finrank ℝ (Matrix (Fin r) (Fin r) ℝ) :=
          Module.finrank_pi_fintype ℝ (M := fun _ : Fin G => Matrix (Fin r) (Fin r) ℝ)
        _ = _ := by simp [hmtrx,Nat.mul_assoc]
    have hdim : finrank ℝ (Z×H)=finrank ℝ Z+G*r*r := by
      rw [Module.finrank_prod,hH]
    exact ⟨N,m,U,γ,op,hN,hU,smγ,cancelWitnessCost (hm.trans hdim) (rank Λ hΛ),hit⟩
  obtain ⟨N,A,m,U,γ,op,hN,count,rows,hit⟩ := compact_witness_projected_charts s
    (normalizedSchurWitnesses G r) (normalizedSchurWitnesses_compact G r) (V ×ˢ univ) domain
    (fun _ _ => ⟨hs,mem_univ _⟩) F sm.continuousOn cost (finrank ℝ Z) localChart
  exact ⟨N∩V,A,count.to_subtype,m,U,γ,op.inter openV,⟨hN,hs⟩,inter_subset_right,rows,
    fun x hx => hit x hx.1⟩

end Projection

section Joint

private local instance chartBilinGroup {X : Type*} [AddCommGroup X] [Module ℝ X] :
    AddCommGroup (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (AddCommGroup (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))
private local instance chartBilinFinite {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] : FiniteDimensional ℝ (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (FiniteDimensional ℝ (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))

variable {X E B Z : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance markedChartGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E) (P : Submodule ℝ X) {G r : ℕ}
  (u : Fin G → X) (L : (i : Fin G) → Basis (Fin r) ℝ (leftAt W C (u i)))
  (R : (i : Fin G) → Basis (Fin r) ℝ (rightAt W C (u i)))

private abbrev Shape := CubicKernelCoordinates (C.ker →ₗ[ℝ] W)
private abbrev Dirs (X : Type*) [AddCommGroup X] [Module ℝ X] (G : ℕ) := Fin G → CubicKernelCoordinates X
private abbrev Axes := B × (Shape W C × Dirs X G)
private abbrev H := SchurNormalArray G r

variable (embed : B → W →ₗ[ℝ] LinearMap.BilinForm ℝ X)
  (axis : B → Fin (finrank ℝ P) → X) (χ : Z → Axes (B := B) (G := G) W C)

private def withWitness (w : Z × H (G := G) (r := r)) : B × JointSource (G := G) (r := r) W C :=
  ((χ w.1).1,(χ w.1).2.1,(χ w.1).2.2,w.2)

private theorem withWitness_smooth {z : Z} (h : ContDiffAt ℝ ∞ χ z) (Λ : H (G := G) (r := r)) :
    ContDiffAt ℝ ∞ (withWitness W C χ) (z,Λ) := by
  have hχ := h.comp (z,Λ) contDiffAt_fst
  exact hχ.fst.prodMk (hχ.snd.fst.prodMk (hχ.snd.snd.prodMk contDiffAt_snd))

private theorem epiFromDerivative {A V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : A → V} {L : A →L[ℝ] V} {x : A} (d : HasFDerivAt f L x) (h : Surjective L) :
    Surjective (fderiv ℝ f x) := by
  rw [d.fderiv]
  exact h

private theorem pullbackRank {A V Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : V → Y) (f : A → V) (x : A) (y : V) (hy : f x = y)
    (df : DifferentiableAt ℝ f x) (dF : DifferentiableAt ℝ F (f x))
    (epi : Surjective (fderiv ℝ f x)) :
    finrank ℝ (fderiv ℝ (F ∘ f) x).range = finrank ℝ (fderiv ℝ F y).range := by
  subst y
  have chain := fderiv_comp x dF df
  have er := congrArg (fun L : A →L[ℝ] Y => L.range) chain
  exact congrArg (fun S : Submodule ℝ Y => finrank ℝ S)
    (er.trans (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr epi)))

private theorem withWitness_epi {z : Z} (h : DifferentiableAt ℝ χ z)
    (epi : Surjective (fderiv ℝ χ z)) (Λ : H (G := G) (r := r)) :
    Surjective (fderiv ℝ (withWitness W C χ) (z,Λ)) := by
  let x := (z,Λ)
  let A := H (G := G) (r := r)
  have fstD : HasFDerivAt (Prod.fst : Z × A → Z) (ContinuousLinearMap.fst ℝ Z A) x := hasFDerivAt_fst
  have sndD : HasFDerivAt (Prod.snd : Z × A → A) (ContinuousLinearMap.snd ℝ Z A) x := hasFDerivAt_snd
  have hχ := h.hasFDerivAt.comp x fstD
  have d := hχ.fst.prodMk (hχ.snd.fst.prodMk (hχ.snd.snd.prodMk sndD))
  refine epiFromDerivative d ?_
  rintro ⟨a,t,v,μ⟩
  obtain ⟨k,eq⟩ := epi (a,t,v)
  refine ⟨(k,μ),?_⟩
  change ((fderiv ℝ χ z k).1,(fderiv ℝ χ z k).2.1,(fderiv ℝ χ z k).2.2,μ)=(a,t,v,μ)
  rw [eq]

/-- Current frame reading in fixed coordinates of the original-center
kernel. The two ways of forming the reading are definitionally equal
when the physical frame and the shape coordinate have equal columns. -/
def materialChartSchurForm (z : Z) (v : X) : MaterialSchurReading C.ker X :=
  markedFrameSchurReading W C embed (χ z).1 ((cubicKernelCoordinatesEquiv _).symm (χ z).2.1) v

private def tupleDirection (z : Z) (i : Fin G) : X := (cubicKernelCoordinatesEquiv X).symm ((χ z).2.2 i)

private def chartPivots : Set Z :=
  ⋂ i,{z | schurFramePivot ((kernelForm W C).flip (u i))
    (materialChartSchurForm W C embed χ z (tupleDirection W C χ z i))}

private theorem pivot_region_open (U : Set Z) (op : IsOpen U)
    (smooth : ContDiffOn ℝ ∞ χ U)
    (se : ∀ z∈U,ContDiffAt ℝ ∞ (fun s => cubicKernelCoordinatesEquiv _ (embed s)) (χ z).1) :
    IsOpen (U ∩ chartPivots W C u embed χ) := by
  let F := fun z i => materialChartSchurForm W C embed χ z (tupleDirection W C χ z i)
  let N (i : Fin G) := {z∈U | schurFramePivot ((kernelForm W C).flip (u i)) (F z i)}
  have hN (i) : IsOpen (N i) := by
    have sm : ContinuousOn (fun z => cubicKernelCoordinatesEquiv _ (F z i)) U := by
      intro z hz
      have d := smooth.contDiffAt (op.mem_nhds hz)
      let e := cubicKernelCoordinatesEquiv (C.ker →ₗ[ℝ] W)
      refine (markedFrameSchurReading_smoothAt W C embed (fun z => (χ z).1)
        (fun z => e.symm (χ z).2.1) (fun z => tupleDirection W C χ z i)
        z ?_ ?_ ?_).continuousAt.continuousWithinAt
      · have de := (se z hz).comp z d.fst
        exact de
      · simpa only [e,LinearEquiv.apply_symm_apply] using d.snd.fst
      · simp only [tupleDirection,LinearEquiv.apply_symm_apply]
        exact contDiffAt_pi.mp d.snd.snd i
    have q := sm.isOpen_inter_preimage op (schurFramePivot_isOpen ((kernelForm W C).flip (u i)))
    change IsOpen {z : Z | z∈U ∧ schurFramePivot ((kernelForm W C).flip (u i))
      ((cubicKernelCoordinatesEquiv (MaterialSchurReading C.ker X)).symm
        (cubicKernelCoordinatesEquiv _ (F z i)))} at q
    simpa only [LinearEquiv.symm_apply_apply,N] using q
  have eq : U∩chartPivots W C u embed χ=U∩⋂ i,N i := by
    ext z
    simp only [chartPivots,mem_inter_iff,mem_iInter,mem_setOf_eq,N,F]
    exact ⟨fun h => ⟨h.1,fun i => ⟨h.1,h.2 i⟩⟩,fun h => ⟨h.1,fun i => (h.2 i).2⟩⟩
  rw [eq]
  exact op.inter (isOpen_iInter_of_finite hN)

set_option maxHeartbeats 1500000 in
/-- Projected ordered charts on the true input source. A source
submersion to the mark, full frame and directions suffices; all
rank-witness coordinates are subsequently removed. The updated
physical register may have a larger dimension than the center one. -/
theorem original_projected_moving_schur_charts (U : Set Z) (openU : IsOpen U) (z₀ : Z) (hz₀ : z₀∈U)
    (s₀ : B) (here : χ z₀=(s₀,cubicKernelCoordinatesEquiv _ C.ker.subtype,fun i => cubicKernelCoordinatesEquiv X (u i)))
    (epi : Surjective (fderiv ℝ χ z₀)) (smooth : ContDiffOn ℝ ∞ χ U)
    (he : embed s₀=W.subtype) (ha : ∀ h,axis s₀ h=(finBasis ℝ P h : X))
    (se : ∀ z∈U,ContDiffAt ℝ ∞ (fun s => cubicKernelCoordinatesEquiv _ (embed s)) (χ z).1)
    (sa : ∀ z∈U,∀ h,ContDiffAt ℝ ∞ (fun s => cubicKernelCoordinatesEquiv _ (axis s h)) (χ z).1)
    (sym : ∀ Q : W,∀ x y : X,Q.val x y=Q.val y x)
    (indL : LinearIndependent ℝ (schurMarkedLeft W C u L))
    (indR : LinearIndependent ℝ (fun k : Fin G × Fin r => (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X)))
    (dimW : finrank ℝ W=2*finrank ℝ X-1) (pos : 1≤finrank ℝ X) (radial : ∀ i,u i∉rightAt W C (u i))
    (J : ℕ) (double : ∀ x y : X,LinearIndependent ℝ ![x,y] → finrank ℝ (schurDoubleStressKernel W x y)≤J) :
    ∃ (N : Set Z) (I : Type) (_ : Countable I) (m : I → ℕ) (V : ∀ i,Set (RealChartSpace (m i)))
      (γ : ∀ i,RealChartSpace (m i) → Z), IsOpen N ∧ z₀∈N ∧ N⊆U ∧
      (∀ i,IsOpen (V i) ∧ ContDiffOn ℝ ∞ (γ i) (V i) ∧ m i+G*(finrank ℝ P-(J+G*r+1))≤finrank ℝ Z) ∧
      ∀ z∈N,∀ (W' : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P' : Submodule ℝ X)
        (T' : C.ker →ₗ[ℝ] W') (v : Fin G → X),
        (∀ i,v i=(cubicKernelCoordinatesEquiv X).symm ((χ z).2.2 i)) →
        W'.subtype.comp T'=(embed (χ z).1).comp ((cubicKernelCoordinatesEquiv _).symm (χ z).2.1) →
        (∀ h,axis (χ z).1 h∈P') → (∀ S : W',∀ x y : X,S.val x y=S.val y x) →
        (∀ i,finrank ℝ (framedSchurForm W' T' (v i)).ker=r) →
        (∀ i,finrank ℝ (framedSchurForm W' T' (v i)).flip.ker=r) →
        (∀ i,¬Surjective (framedSchurNormal W' P' T' (v i))) → z∈⋃ i,γ i '' V i := by
  let dom := U∩chartPivots W C u embed χ
  have od := pivot_region_open W C u embed χ U openU smooth se
  have center : z₀∈dom := by
    refine ⟨hz₀,mem_iInter.mpr (fun i => ?_)⟩
    change schurFramePivot ((kernelForm W C).flip (u i))
      (markedFrameSchurReading W C embed (χ z₀).1 ((cubicKernelCoordinatesEquiv _).symm (χ z₀).2.1)
        ((cubicKernelCoordinatesEquiv X).symm ((χ z₀).2.2 i)))
    rw [here]
    simp only [LinearEquiv.symm_apply_apply,markedFrameSchurReading,he]
    exact schurFramePivot_self _
  let F := markedFrameSchurEquations W C P u L R embed axis
  let lift := withWitness (r := r) W C χ
  let g := F ∘ lift
  have dg : ContDiffOn ℝ ∞ g (dom ×ˢ univ) := by
    rintro ⟨z,Λ⟩ hz
    have hχ := smooth.contDiffAt (openU.mem_nhds hz.1.1)
    have hF : ContDiffAt ℝ ∞ F (lift (z,Λ)) := markedFrameSchurEquations_smoothAt W C P u L R embed axis
      _ (se z hz.1.1) (sa z hz.1.1) (mem_iInter.mp hz.1.2)
    exact (hF.comp (z,Λ) (withWitness_smooth W C χ hχ Λ)).contDiffWithinAt
  have at₀ := smooth.contDiffAt (openU.mem_nhds hz₀)
  have price (Λ : H (G := G) (r := r)) (valid : Λ∈normalizedSchurWitnesses G r) :
      G*r*r+G*(finrank ℝ P-(J+G*r+1))≤finrank ℝ (fderiv ℝ g (z₀,Λ)).range := by
    have fixed : lift (z₀,Λ)=(s₀,jointOrigin W C u Λ) := by
      change ((χ z₀).1,(χ z₀).2.1,(χ z₀).2.2,Λ)=_
      rw [here] <;> rfl
    have atF : ContDiffAt ℝ ∞ F (lift (z₀,Λ)) := markedFrameSchurEquations_smoothAt W C P u L R embed axis
      _ (se z₀ hz₀) (sa z₀ hz₀) (mem_iInter.mp center.2)
    have direct := markedFrameSchurEquations_rank W C P u L R embed axis s₀ he ha
      (by simpa only [here] using se z₀ hz₀) (fun h => by simpa only [here] using sa z₀ hz₀ h)
      Λ sym indL indR dimW pos radial (normalizedSchurWitnesses_ne_zero valid) J double
    have ranks := pullbackRank F lift (z₀,Λ) (s₀,jointOrigin W C u Λ) fixed
      ((withWitness_smooth W C χ at₀ Λ).differentiableAt (by simp))
      (atF.differentiableAt (by simp))
      (withWitness_epi W C χ (at₀.differentiableAt (by simp)) epi Λ)
    exact direct.trans_eq ranks.symm
  obtain ⟨N,I,c,m,V,γ,op,live,sub,good,proj⟩ := project_registered_witnesses z₀ dom od center g dg
    (G*(finrank ℝ P-(J+G*r+1))) price
  refine ⟨N,I,c,m,V,γ,op,live,fun _ h => (sub h).1,good,?_⟩
  intro z hz W' P' T' v hv frame incl sy left right fail
  let Q := fun i => (kernelForm W C).flip (u i)
  have sameReading (y : X) : framedSchurForm W' T' y=materialChartSchurForm W C embed χ z y := by
    ext k x
    exact DFunLike.congr_fun (DFunLike.congr_fun (LinearMap.congr_fun frame k) y) x
  have piv (i) : schurFramePivot (Q i) (framedSchurForm W' T' (v i)) := by
    rw [sameReading,hv]
    exact mem_iInter.mp (sub hz).2 i
  have l (i) : finrank ℝ (framedSchurForm W' T' (v i)).ker=finrank ℝ (Q i).ker :=
    (left i).trans ((Module.finrank_eq_card_basis (L i)).trans (Fintype.card_fin r)).symm
  have t (i) : finrank ℝ (framedSchurForm W' T' (v i)).flip.ker=finrank ℝ (Q i).flip.ker :=
    (right i).trans ((Module.finrank_eq_card_basis (R i)).trans (Fintype.card_fin r)).symm
  obtain ⟨Λ,valid,zero⟩ := original_moving_schur_witness W' P' T' v (axis (χ z).1) incl
    Q L R piv l t sy fail
  apply proj z hz
  refine ⟨Λ,valid,?_⟩
  change materialJointSchurEquations Q L R
    (fun i => materialChartSchurForm W C embed χ z ((cubicKernelCoordinatesEquiv X).symm ((χ z).2.2 i)))
    (fun h => materialChartSchurForm W C embed χ z (axis (χ z).1 h)) Λ=0
  simpa only [hv,sameReading] using zero

end Joint

#print axioms materialChartSchurForm
#print axioms original_projected_moving_schur_charts

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
