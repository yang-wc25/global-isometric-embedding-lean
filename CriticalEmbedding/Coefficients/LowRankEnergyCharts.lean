import CriticalEmbedding.Coefficients.NominatedRootVariation
import CriticalEmbedding.Coefficients.ComplexRectangularRank
import Mathlib.Analysis.Matrix.Normed

/-! Low-rank four-column coefficients on the actual spheres. A selected graph
two-plane in the four-dimensional kernel costs four marking variables. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter MeasureTheory Matrix Module Submodule GlobalEmbedding.Paper Stress Incidence Incidence.OldRows Incidence.OldClassification
open Incidence.FundedGraph (OldLine)
open scoped ContDiff Topology BigOperators Classical InnerProductSpace Matrix.Norms.Elementwise

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {n h : ℕ}

abbrev FourKernelGraph := Matrix (Fin 2) (Fin 2) ℝ

def fourKernelPlaneRead (b : Basis (Fin h) ℝ V) (e : (Fin 2 ⊕ Fin 2) ≃ Fin 4) (T : FourKernelGraph) :
    (FourEnergy →ₗ[ℝ] V) →ₗ[ℝ] Matrix (Fin h) (Fin 2) ℝ where
  toFun A := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis b A * (materialGraphPlane e T).transpose
  map_add' A B := by rw [map_add,Matrix.add_mul]
  map_smul' c A := by rw [map_smul,Matrix.smul_mul]; rfl

theorem fourKernelPlaneRead_onto (b : Basis (Fin h) ℝ V) (e : (Fin 2 ⊕ Fin 2) ≃ Fin 4) (T : FourKernelGraph) :
    Surjective (fourKernelPlaneRead b e T) := by
  intro Z
  obtain ⟨A,hA⟩ := graphKernelNormal_surjective (K := ℝ) (a := h) (r := 4) (b := 2) e T Z
  obtain ⟨B,hB⟩ := (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis b).surjective A
  refine ⟨B,?_⟩
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis b B * (materialGraphPlane e T).transpose=Z
  rw [hB]
  exact hA

/-- Every cap-two coefficient, including rank zero or one, has a graph
in its actual right kernel in one of finitely many pivot charts. -/
theorem rank_two_has_fourKernelPlane (b : Basis (Fin h) ℝ V) (B : FourEnergy →ₗ[ℝ] V)
    (low : Module.finrank ℝ B.range≤2) :
    ∃ j : Fin 2 ↪ Fin 4,∃ T : FourKernelGraph,fourKernelPlaneRead b (completeFirstPivot j).choose T B=0 := by
  let d := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let M := LinearMap.toMatrix d b B
  have hr : M.rank=Module.finrank ℝ B.range := by
    change (LinearMap.toMatrix d b B).rank=Module.finrank ℝ B.range
    rw [Matrix.rank_eq_finrank_range_toLin _ b d,Matrix.toLin_toMatrix]
  have hn := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank+Module.finrank ℝ M.mulVecLin.ker=Module.finrank ℝ (Fin 4 → ℝ) at hn
  rw [Module.finrank_fin_fun] at hn
  exact exists_graphInSampleKernel M (show 2≤Module.finrank ℝ M.mulVecLin.ker by omega)

theorem energyRadial_self (B : FourEnergy →ₗ[ℝ] V) :
    coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) B B=‖fourEnergyColumns B‖^2 := by
  change inner ℝ (fourEnergyColumns B) (fourEnergyColumns B)=_
  exact real_inner_self_eq_norm_sq _

/-- At a positive-energy graph zero, the normal map retains its entire
two-column range on the tangent space of the single coefficient sphere. -/
theorem fourKernelPlaneRead_tangent_onto (b : Basis (Fin h) ℝ V) (e : (Fin 2 ⊕ Fin 2) ≃ Fin 4)
    (T : FourKernelGraph) (B : FourEnergy →ₗ[ℝ] V) (nonzero : fourEnergyColumns B≠0)
    (kernel : fourKernelPlaneRead b e T B=0) :
    let L := coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) B
    Surjective ((fourKernelPlaneRead b e T).domRestrict L.ker) := by
  intro L y
  obtain ⟨C,hC⟩ := fourKernelPlaneRead_onto b e T y
  let D := C-(L C/L B)•B
  have n : L B≠0 := by
    change coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) B B≠0
    rw [energyRadial_self]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr nonzero)
  have tang : L D=0 := by simp only [D,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ n,sub_self]
  refine ⟨⟨D,tang⟩,?_⟩
  change fourKernelPlaneRead b e T (C-(L C/L B)•B)=y
  rw [map_sub,map_smul,kernel,smul_zero,sub_zero,hC]

/-- On the actual nonpolar first incidence the graph equations are still
surjective. Only the nominated coefficient pays its two normal columns;
all other variations restore the already imposed first equation. -/
theorem retained_fourKernelPlane_onto
    (B : OldLine n → FourEnergy →ₗ[ℝ] V) (row : OldLine n → Module.Dual ℝ W) (l : V) (r : OldLine n → FourEnergy)
    (j : OldLine n) (k : ℕ) (hk : k≤Fintype.card (OldLine n)-1) (κ : ℝ) (hκ : 0<κ)
    (floor : ∀ s : Finset (OldLine n),s.card=k → ∀ w,κ*‖w‖^2≤∑ i∈s,(row i w)^2)
    (nonpolar : ∀ i,i≠j → heightRieszColumns l (r i)∉Submodule.span ℝ {fourEnergyColumns (B i)})
    (b : Basis (Fin h) ℝ V) (e : (Fin 2 ⊕ Fin 2) ≃ Fin 4) (T : FourKernelGraph)
    (nonzero : fourEnergyColumns (B j)≠0) (kernel : fourKernelPlaneRead b e T (B j)=0) :
    let F := energySphereReading B row l r
    Surjective (fun u : F.ker => fourKernelPlaneRead b e T (u.val.val j)) := by
  intro F target
  obtain ⟨H,paid⟩ := fourKernelPlaneRead_tangent_onto b e T (B j) nonzero kernel target
  obtain ⟨u,eq⟩ := retained_nonpolar_coefficient_onto B row l r j k hk κ hκ floor nonpolar H.val H.property
  exact ⟨u,(congrArg (fourKernelPlaneRead b e T) eq).trans paid⟩

theorem fourKernel_normal_dimension (h : ℕ) :
    Module.finrank ℝ (Matrix (Fin h) (Fin 2) ℝ)=2*h ∧ Module.finrank ℝ FourKernelGraph=4 := by
  constructor <;> simp [FourKernelGraph,Module.finrank_matrix,Nat.mul_comm]

/-- The four graph variables, after the 2h independent normal equations,
give the stated absolute cap-two codimension at each nominated label. -/
theorem fourKernel_rank_two_codimension {h : ℕ} (hh : 2≤h) :
    Module.finrank ℝ (Matrix (Fin h) (Fin 2) ℝ)-Module.finrank ℝ FourKernelGraph=2*(h-2) := by
  rw [(fourKernel_normal_dimension h).1,(fourKernel_normal_dimension h).2]
  omega

section SmoothCharts

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {w : ℕ}

abbrev FourColumnFamily (n : ℕ) (V : Type*) [NormedAddCommGroup V] :=
  OldLine n → EnergyColumnSpace V

abbrev FourGraphSource (n : ℕ) (V : Type*) [NormedAddCommGroup V] (X : Type*) :=
  FourColumnFamily n V × X × FourKernelGraph

private def graphColumnEntries (b : Basis (Fin h) ℝ V) :
    EnergyColumnSpace V →L[ℝ] Matrix (Fin h) (Fin 4) ℝ :=
  ((LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis b).toLinearMap.comp
    energyColumnEquiv.symm.toLinearMap).toContinuousLinearMap

private theorem fourGraph_contDiff (e : (Fin 2 ⊕ Fin 2) ≃ Fin 4) :
    ContDiff ℝ ∞ (fun (T : FourKernelGraph) i j => materialGraphPlane e T i j) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  obtain ⟨j,rfl⟩ := e.surjective j
  cases j with
  | inl j =>
    simp only [materialGraphPlane,Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq,Matrix.fromCols_apply_inl]
    exact contDiff_const
  | inr j =>
    simpa only [materialGraphPlane,Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq,Matrix.fromCols_apply_inr] using!
      (contDiff_pi.mp (contDiff_pi.mp (contDiff_id : ContDiff ℝ ∞ (id : FourKernelGraph → FourKernelGraph)) i) j)

/-- Actual sphere equations, the first marked scalar equations, and the
right-kernel graph at the nominated coefficient. An additional smooth
polynomial at the mark enters through the additive term. -/
def fourGraphEquations (R : OldLine n → ℝ) (row : X → OldLine n → Module.Dual ℝ (Fin w → ℝ))
    (l : X → V) (r : X → OldLine n → FourEnergy) (add : X → Fin w → ℝ)
    (j : OldLine n) (b : Basis (Fin h) ℝ V) (e : (Fin 2 ⊕ Fin 2) ≃ Fin 4)
    (z : FourGraphSource n V X) :
    (OldLine n → ℝ) × (Fin w → ℝ) × Matrix (Fin h) (Fin 2) ℝ :=
  (fun i => inner ℝ (z.1 i) (z.1 i)-(R i)^2,
   fun a => (∑ i,row z.2.1 i (Pi.single a 1) * inner ℝ (l z.2.1) (energyColumnOperator (z.1 i) (r z.2.1 i))) + add z.2.1 a,
   graphColumnEntries b (z.1 j) * (materialGraphPlane e z.2.2).transpose)

theorem fourGraphEquations_smooth (R : OldLine n → ℝ) (row : X → OldLine n → Module.Dual ℝ (Fin w → ℝ))
    (l : X → V) (r : X → OldLine n → FourEnergy) (add : X → Fin w → ℝ)
    (j : OldLine n) (b : Basis (Fin h) ℝ V) (e : (Fin 2 ⊕ Fin 2) ≃ Fin 4) (O : Set X)
    (hrow : ∀ i a,ContDiffOn ℝ ∞ (fun x => row x i (Pi.single a 1)) O)
    (hl : ContDiffOn ℝ ∞ l O) (hr : ∀ i,ContDiffOn ℝ ∞ (fun x => r x i) O) (hd : ContDiffOn ℝ ∞ add O) :
    ContDiffOn ℝ ∞ (fourGraphEquations R row l r add j b e)
      ((fun z : FourGraphSource n V X => z.2.1) ⁻¹' O) := by
  let x (z : FourGraphSource n V X) := z.2.1
  have hx : ContDiff ℝ ∞ x := contDiff_fst.comp contDiff_snd
  have ha (i : OldLine n) : ContDiff ℝ ∞ (fun z : FourGraphSource n V X => z.1 i) :=
    (contDiff_pi.mp (contDiff_id : ContDiff ℝ ∞ (id : FourColumnFamily n V → FourColumnFamily n V)) i).comp contDiff_fst
  have smoothG : ContDiff ℝ ∞ (fun z : FourGraphSource n V X => fun i k => materialGraphPlane e z.2.2 i k) :=
    (fourGraph_contDiff e).comp (contDiff_snd.comp contDiff_snd)
  have hsM := (graphColumnEntries b).contDiff.comp (ha j)
  apply ContDiffOn.prodMk
  · apply contDiffOn_pi.mpr
    intro i
    exact ((ha i).inner ℝ (ha i)).contDiffOn.sub contDiffOn_const
  apply ContDiffOn.prodMk
  · apply contDiffOn_pi.mpr
    intro a
    change ContDiffOn ℝ ∞ (fun s : FourGraphSource n V X =>
      (∑ i,row (x s) i (Pi.single a 1) * inner ℝ (l (x s)) (energyColumnOperator (s.1 i) (r (x s) i))) +
        add (x s) a) _
    refine ContDiffOn.add ?_ ((contDiffOn_pi.mp hd a).comp hx.contDiffOn (mapsTo_preimage _ _))
    apply ContDiffOn.sum
    intro i _
    have hop : ContDiff ℝ ∞ (fun z : FourGraphSource n V X => energyColumnOperator (z.1 i)) :=
      (energyColumnOperator : EnergyColumnSpace V →L[ℝ] (FourEnergy →L[ℝ] V)).contDiff.comp (ha i)
    exact ((hrow i a).comp hx.contDiffOn (mapsTo_preimage _ _)).mul
      ((hl.comp hx.contDiffOn (mapsTo_preimage _ _)).inner ℝ
        (hop.contDiffOn.clm_apply
          ((hr i).comp hx.contDiffOn (mapsTo_preimage _ _))))
  · apply contDiffOn_pi.mpr
    intro a
    apply contDiffOn_pi.mpr
    intro c
    change ContDiffOn ℝ ∞ (fun z : FourGraphSource n V X =>
      ∑ s, graphColumnEntries b (z.1 j) a s * materialGraphPlane e z.2.2 c s) _
    exact ContDiffOn.sum fun s _ => ((contDiff_pi.mp (contDiff_pi.mp hsM a) s).mul
      (contDiff_pi.mp (contDiff_pi.mp smoothG c) s)).contDiffOn

def columnFirstRead (row : OldLine n → Module.Dual ℝ (Fin w → ℝ)) (l : V)
    (r : OldLine n → FourEnergy) : FourColumnFamily n V →L[ℝ] (Fin w → ℝ) :=
  ((dualEntries w).toLinearMap.comp ((scalarIncidenceVariation row l r).comp
    (LinearEquiv.piCongrRight fun _ : OldLine n => (energyColumnEquiv (V := V)).symm).toLinearMap)).toContinuousLinearMap

private def columnGraphRead (j : OldLine n) (b : Basis (Fin h) ℝ V) (e : (Fin 2 ⊕ Fin 2) ≃ Fin 4)
    (T : FourKernelGraph) : FourColumnFamily n V →L[ℝ] Matrix (Fin h) (Fin 2) ℝ :=
  ((fourKernelPlaneRead b e T).comp (energyColumnEquiv.symm.toLinearMap.comp (LinearMap.proj j))).toContinuousLinearMap

theorem columnFirstRead_eval (row : OldLine n → Module.Dual ℝ (Fin w → ℝ)) (l : V)
    (r : OldLine n → FourEnergy) (B : FourColumnFamily n V) (a : Fin w) :
    columnFirstRead row l r B a = ∑ i,row i (Pi.single a 1) * inner ℝ l (energyColumnOperator (B i) (r i)) := by
  change dualEntries w (scalarIncidenceVariation row l r (fun i => (energyColumnEquiv (V := V)).symm (B i))) a=_
  rw [dualEntries_apply,scalarIncidenceVariation_apply]
  rfl

theorem columnFirstRead_on_columns (row : OldLine n → Module.Dual ℝ (Fin w → ℝ)) (l : V)
    (r : OldLine n → FourEnergy) (H : OldLine n → FourEnergy →ₗ[ℝ] V) :
    columnFirstRead row l r (fun i => fourEnergyColumns (H i)) = dualEntries w (scalarIncidenceVariation row l r H) := by
  have he : (fun i => (energyColumnEquiv (V := V)).symm (fourEnergyColumns (H i)))=H :=
    funext fun i => (energyColumnEquiv (V := V)).symm_apply_apply (H i)
  exact congrArg (fun A => dualEntries w (scalarIncidenceVariation row l r A)) he

private theorem columnGraphRead_on_columns (j : OldLine n) (b : Basis (Fin h) ℝ V)
    (e : (Fin 2 ⊕ Fin 2) ≃ Fin 4) (T : FourKernelGraph) (H : OldLine n → FourEnergy →ₗ[ℝ] V) :
    columnGraphRead j b e T (fun i => fourEnergyColumns (H i))=fourKernelPlaneRead b e T (H j) :=
  congrArg (fourKernelPlaneRead b e T) ((energyColumnEquiv (V := V)).symm_apply_apply (H j))

/-- The full derivative in unconstrained Euclidean coefficients reproduces
the separate radial, first-incidence and graph readings. All marked and
polynomial parameters are held at the nominated values. -/
theorem fourGraphEquations_vertical (R : OldLine n → ℝ) (row : X → OldLine n → Module.Dual ℝ (Fin w → ℝ))
    (l : X → V) (r : X → OldLine n → FourEnergy) (add : X → Fin w → ℝ)
    (j : OldLine n) (b : Basis (Fin h) ℝ V) (e : (Fin 2 ⊕ Fin 2) ≃ Fin 4)
    (z : FourGraphSource n V X) (D : FourColumnFamily n V)
    (hs : DifferentiableAt ℝ (fourGraphEquations R row l r add j b e) z) :
    fderiv ℝ (fourGraphEquations R row l r add j b e) z (D,0,0) =
      (fun i => 2*inner ℝ (z.1 i) (D i), columnFirstRead (row z.2.1) (l z.2.1) (r z.2.1) D,
       columnGraphRead j b e z.2.2 D) := by
  let γ (t : ℝ) : FourGraphSource n V X := (z.1+t•D,z.2)
  have coeff : HasDerivAt (fun t : ℝ => z.1+t•D) D 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    change HasDerivAt (fun t : ℝ => z.1 i + t • D i) (D i) 0
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (D i)).const_add (z.1 i)
  have ray : HasDerivAt γ (D,0,0) 0 := coeff.prodMk (hasDerivAt_const _ z.2)
  have γ0 : γ 0=z := by simp [γ]
  have actual : HasDerivAt (fun t => fourGraphEquations R row l r add j b e (γ t))
      (fderiv ℝ (fourGraphEquations R row l r add j b e) z (D,0,0)) 0 := by
    have ht : HasFDerivAt (fourGraphEquations R row l r add j b e)
        (fderiv ℝ (fourGraphEquations R row l r add j b e) z) (γ 0) := by rw [γ0]; exact hs.hasFDerivAt
    exact ht.comp_hasDerivAt 0 ray
  apply actual.unique
  apply HasDerivAt.prodMk
  · apply hasDerivAt_pi.mpr
    intro i
    have hi := hasDerivAt_pi.mp coeff i
    convert (hi.inner ℝ hi).sub_const ((R i)^2) using 1
    all_goals simp only [γ,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,zero_smul,add_zero,real_inner_comm (D i) (z.1 i),two_mul]
  apply HasDerivAt.prodMk
  · have heq : (fun t : ℝ => (fourGraphEquations R row l r add j b e (γ t)).2.1) =
        fun t => columnFirstRead (row z.2.1) (l z.2.1) (r z.2.1) (z.1+t•D) + add z.2.1 := by
      funext t a
      rw [Pi.add_apply,columnFirstRead_eval]
      rfl
    change HasDerivAt (fun t => (fourGraphEquations R row l r add j b e (γ t)).2.1)
      (columnFirstRead (row z.2.1) (l z.2.1) (r z.2.1) D) 0
    rw [heq]
    exact ((columnFirstRead (row z.2.1) (l z.2.1) (r z.2.1)).hasFDerivAt.comp_hasDerivAt 0 coeff).add_const (add z.2.1)
  · exact (columnGraphRead j b e z.2.2).hasFDerivAt.comp_hasDerivAt 0 coeff

/-- The sphere radii can be varied independently before restricting to their
common level. On that level, the remaining first and graph equations
are jointly submersive in the coefficient directions. -/
theorem fourGraphEquations_onto (R : OldLine n → ℝ) (row : X → OldLine n → Module.Dual ℝ (Fin w → ℝ))
    (l : X → V) (r : X → OldLine n → FourEnergy) (add : X → Fin w → ℝ)
    (j : OldLine n) (b : Basis (Fin h) ℝ V) (e : (Fin 2 ⊕ Fin 2) ≃ Fin 4)
    (B : OldLine n → FourEnergy →ₗ[ℝ] V) (x : X) (T : FourKernelGraph)
    (positive : ∀ i,fourEnergyColumns (B i)≠0) (kernel : fourKernelPlaneRead b e T (B j)=0)
    (regular : w=0 ∨ ∃ (k : ℕ) (κ : ℝ),k≤Fintype.card (OldLine n)-1 ∧ 0<κ ∧
      (∀ s : Finset (OldLine n),s.card=k → ∀ v,κ*‖v‖^2≤∑ i∈s,(row x i v)^2) ∧
      ∀ i,i≠j → heightRieszColumns (l x) (r x i)∉Submodule.span ℝ {fourEnergyColumns (B i)}) :
    let z : FourGraphSource n V X := (fun i => fourEnergyColumns (B i),x,T)
    DifferentiableAt ℝ (fourGraphEquations R row l r add j b e) z →
    Surjective (fderiv ℝ (fourGraphEquations R row l r add j b e) z) := by
  intro z hs y
  let L i := coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (B i)
  have hL i : L i (B i)≠0 := by
    change coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (B i) (B i) ≠ 0
    rw [energyRadial_self]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (positive i))
  let t i := y.1 i/(2*L i (B i))
  let D i := t i • B i
  let f := scalarIncidenceVariation (row x) (l x) (r x)
  let remain := (dualEntries w).symm y.2.1-f D
  obtain ⟨Y,hY⟩ := fourKernelPlaneRead_tangent_onto b e T (B j) (positive j) kernel y.2.2
  have solve : ∃ H : OldLine n → FourEnergy →ₗ[ℝ] V,H j=Y.val ∧ (∀ i,L i (H i)=0) ∧ f H=remain := by
    rcases regular with no | ⟨k,κ,hk,hκ,floor,nonpolar⟩
    · subst w
      let H i := if i=j then Y.val else 0
      refine ⟨H,by simp [H],?_,?_⟩
      · intro i
        by_cases hi : i=j
        · subst i
          change L j (if j=j then Y.val else 0)=0
          rw [if_pos rfl]
          exact Y.property
        · simp [H,hi]
      · apply LinearMap.ext
        intro v
        have hv : v=0 := Subsingleton.elim _ _
        simp only [hv,map_zero]
    · obtain ⟨H,hj,ht,he⟩ := exists_nonpolar_readings_with_fixed_coefficient
        (row x) j k hk κ hκ floor B (l x) (r x) nonpolar Y.val Y.property remain
      refine ⟨H,hj,ht,?_⟩
      apply LinearMap.ext
      intro v
      change scalarIncidenceVariation (row x) (l x) (r x) H v = remain v
      rw [scalarIncidenceVariation_apply]
      exact he v
  obtain ⟨H,hj,htan,hH⟩ := solve
  let Δ i := fourEnergyColumns ((D+H) i)
  refine ⟨(Δ,0,0),?_⟩
  rw [fourGraphEquations_vertical R row l r add j b e z Δ hs]
  apply Prod.ext
  · ext i
    change 2*(L i ((D+H) i))=y.1 i
    rw [Pi.add_apply,map_add,htan i,add_zero]
    change 2*(L i (t i • B i))=_
    rw [map_smul,smul_eq_mul]
    dsimp [t]
    field_simp [hL i] <;> ring
  apply Prod.ext
  · rw [columnFirstRead_on_columns]
    change dualEntries w (f (D+H))=y.2.1
    rw [map_add,hH]
    have paid : f D+remain=(dualEntries w).symm y.2.1 := by dsimp [remain]; abel
    rw [paid,LinearEquiv.apply_symm_apply]
  · rw [columnGraphRead_on_columns]
    change fourKernelPlaneRead b e T (D j+H j)=_
    rw [map_add,hj,show fourKernelPlaneRead b e T (D j)=0 by simp [D,kernel],zero_add]
    exact hY

/-- A genuine IFT chart of the marked low-rank incidence on the product
of the actual positive energy spheres. The domain dimension includes the
four plane variables and pays all 2h independent normal equations. -/
theorem fourKernelPlane_local_chart_at (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
    (row : X → OldLine n → Module.Dual ℝ (Fin w → ℝ))
    (l : X → V) (r : X → OldLine n → FourEnergy) (add : X → Fin w → ℝ)
    (O : Set X) (ho : IsOpen O) (hrow : ∀ i a,ContDiffOn ℝ ∞ (fun x => row x i (Pi.single a 1)) O)
    (hl : ContDiffOn ℝ ∞ l O) (hr : ∀ i,ContDiffOn ℝ ∞ (fun x => r x i) O) (hd : ContDiffOn ℝ ∞ add O)
    (j : OldLine n) (b : Basis (Fin h) ℝ V) (B : OldLine n → FourEnergy →ₗ[ℝ] V) (x : X) (hx : x∈O)
    (energy : ∀ i,‖fourEnergyColumns (B i)‖^2=(R i)^2)
    (first : dualEntries w (scalarIncidenceVariation (row x) (l x) (r x) B)+add x=0)
    (u : Fin 2 ↪ Fin 4) (T : FourKernelGraph) (kernel : fourKernelPlaneRead b (completeFirstPivot u).choose T (B j)=0)
    (regular : w=0 ∨ ∃ (k : ℕ) (κ : ℝ),k≤Fintype.card (OldLine n)-1 ∧ 0<κ ∧
      (∀ s : Finset (OldLine n),s.card=k → ∀ v,κ*‖v‖^2≤∑ i∈s,(row x i v)^2) ∧
      ∀ i,i≠j → heightRieszColumns (l x) (r x i)∉Submodule.span ℝ {fourEnergyColumns (B i)}) :
      let G := fourGraphEquations R row l r add j b (completeFirstPivot u).choose
      let z : FourGraphSource n V X := (fun i => fourEnergyColumns (B i),x,T)
      let K := (fderiv ℝ G z).ker
      Module.finrank ℝ K + Fintype.card (OldLine n) + w + 2*h =
        Module.finrank ℝ (FourColumnFamily n V)+Module.finrank ℝ X+4 ∧
      ∃ (U : Set (FourGraphSource n V X)) (W : Set K) (g : K → FourGraphSource n V X),
        IsOpen U ∧ z∈U ∧ IsOpen W ∧ (0:K)∈W ∧ ContDiffOn ℝ ∞ g W ∧ g '' W=U∩G ⁻¹' {0} := by
  intro G z K
  let D := (fun s : FourGraphSource n V X => s.2.1) ⁻¹' O
  have hD : IsOpen D := ho.preimage (continuous_fst.comp continuous_snd)
  have hz : z∈D := hx
  have smooth := fourGraphEquations_smooth R row l r add j b (completeFirstPivot u).choose O hrow hl hr hd
  have pos (i) : fourEnergyColumns (B i)≠0 := by
    intro he
    have h := energy i
    rw [he,norm_zero,zero_pow (by decide : 2≠0)] at h
    exact (ne_of_gt (sq_pos_of_pos (hR i))) h.symm
  have onto := fourGraphEquations_onto R row l r add j b (completeFirstPivot u).choose B x T pos kernel
    regular ((smooth.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp))
  have zero : G z=0 := by
    apply Prod.ext
    · ext i
      change inner ℝ (fourEnergyColumns (B i)) (fourEnergyColumns (B i))-(R i)^2=0
      rw [real_inner_self_eq_norm_sq,energy i,sub_self]
    apply Prod.ext
    · ext a
      change (∑ i, row x i (Pi.single a 1) * inner ℝ (l x) (energyColumnOperator (fourEnergyColumns (B i)) (r x i))) + add x a = 0
      simpa only [energyColumnOperator_apply,Pi.zero_apply,Pi.add_apply,dualEntries_apply,scalarIncidenceVariation_apply]
        using congrFun first a
    · exact (columnGraphRead_on_columns j b _ T B).trans kernel
  obtain ⟨dim,U,W,g,hU,hzU,_,hW,h0,hg,eq⟩ := GlobalEmbedding.Paper.regular_level_local_graph hD smooth hz zero onto
  refine ⟨?_,U,W,g,hU,hzU,hW,h0,hg,eq⟩
  have held := (fourKernel_normal_dimension h).1
  have graph := (fourKernel_normal_dimension h).2
  change Module.finrank ℝ K+Module.finrank ℝ ((OldLine n → ℝ) × (Fin w → ℝ) × Matrix (Fin h) (Fin 2) ℝ)=
    Module.finrank ℝ (FourColumnFamily n V × X × FourKernelGraph) at dim
  simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Module.finrank_fin_fun,held,graph] at dim
  simpa only [Fintype.card_fin,Nat.add_assoc] using dim

/-- Rank at most two supplies one of the finitely many right-kernel
coordinate diagrams used by the marked incidence charts. -/
theorem fourKernelPlane_local_chart (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
    (row : X → OldLine n → Module.Dual ℝ (Fin w → ℝ))
    (l : X → V) (r : X → OldLine n → FourEnergy) (add : X → Fin w → ℝ)
    (O : Set X) (ho : IsOpen O) (hrow : ∀ i a,ContDiffOn ℝ ∞ (fun x => row x i (Pi.single a 1)) O)
    (hl : ContDiffOn ℝ ∞ l O) (hr : ∀ i,ContDiffOn ℝ ∞ (fun x => r x i) O) (hd : ContDiffOn ℝ ∞ add O)
    (j : OldLine n) (b : Basis (Fin h) ℝ V) (B : OldLine n → FourEnergy →ₗ[ℝ] V) (x : X) (hx : x∈O)
    (energy : ∀ i,‖fourEnergyColumns (B i)‖^2=(R i)^2)
    (first : dualEntries w (scalarIncidenceVariation (row x) (l x) (r x) B)+add x=0)
    (low : Module.finrank ℝ (B j).range≤2) (k : ℕ) (hk : k≤Fintype.card (OldLine n)-1)
    (κ : ℝ) (hκ : 0<κ) (floor : ∀ s : Finset (OldLine n),s.card=k → ∀ v,κ*‖v‖^2≤∑ i∈s,(row x i v)^2)
    (nonpolar : ∀ i,i≠j → heightRieszColumns (l x) (r x i)∉Submodule.span ℝ {fourEnergyColumns (B i)}) :
    ∃ (u : Fin 2 ↪ Fin 4) (T : FourKernelGraph),
      let G := fourGraphEquations R row l r add j b (completeFirstPivot u).choose
      let z : FourGraphSource n V X := (fun i => fourEnergyColumns (B i),x,T)
      let K := (fderiv ℝ G z).ker
      Module.finrank ℝ K + Fintype.card (OldLine n) + w + 2*h =
        Module.finrank ℝ (FourColumnFamily n V)+Module.finrank ℝ X+4 ∧
      ∃ (U : Set (FourGraphSource n V X)) (W : Set K) (g : K → FourGraphSource n V X),
        IsOpen U ∧ z∈U ∧ IsOpen W ∧ (0:K)∈W ∧ ContDiffOn ℝ ∞ g W ∧ g '' W=U∩G ⁻¹' {0} := by
  obtain ⟨u,T,kernel⟩ := rank_two_has_fourKernelPlane b (B j) low
  exact ⟨u,T,fourKernelPlane_local_chart_at R hR row l r add O ho hrow hl hr hd j b B x hx
    energy first u T kernel (Or.inr ⟨k,κ,hk,hκ,floor,nonpolar⟩)⟩

/-- Each fixed finite pivot has a countable family of Euclidean charts. The
target chart may be shrunk to any nominated open subset, including the
nonpolar locus of the original first incidence. Forgetting the graph
coordinates preserves all the original energy and first equations. -/
theorem countable_low_rank_energy_charts (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
    (row : X → OldLine n → Module.Dual ℝ (Fin w → ℝ))
    (l : X → V) (r : X → OldLine n → FourEnergy) (add : X → Fin w → ℝ)
    (O : Set X) (ho : IsOpen O) (hrow : ∀ i a,ContDiffOn ℝ ∞ (fun x => row x i (Pi.single a 1)) O)
    (hl : ContDiffOn ℝ ∞ l O) (hr : ∀ i,ContDiffOn ℝ ∞ (fun x => r x i) O) (hd : ContDiffOn ℝ ∞ add O)
    (j : OldLine n) (b : Basis (Fin h) ℝ V) (u : Fin 2 ↪ Fin 4)
    (Q : Set (FourColumnFamily n V × X)) (hq : IsOpen Q) :
    let proj (s : FourGraphSource n V X) := (s.1,s.2.1)
    let G := fourGraphEquations R row l r add j b (completeFirstPivot u).choose
    let D := Module.finrank ℝ (FourColumnFamily n V)+Module.finrank ℝ X+4-(Fintype.card (OldLine n)+w+2*h)
    let S : Set (FourGraphSource n V X) := {s | G s=0 ∧ s.2.1∈O ∧ proj s∈Q ∧
      (w=0 ∨ ∃ (k : ℕ) (κ : ℝ),k≤Fintype.card (OldLine n)-1 ∧ 0<κ ∧
        (∀ t : Finset (OldLine n),t.card=k → ∀ v,κ*‖v‖^2≤∑ i∈t,(row s.2.1 i v)^2) ∧
        ∀ i,i≠j → heightRieszColumns (l s.2.1) (r s.2.1 i)∉Submodule.span ℝ {s.1 i})}
    ∃ (t : Set S),t.Countable ∧ ∃ (W : t → Set (Fin D → ℝ)) (g : t → (Fin D → ℝ) → FourColumnFamily n V × X),
      (∀ i,IsOpen (W i) ∧ ContDiffOn ℝ ∞ (g i) (W i) ∧ g i '' W i⊆Q ∩ proj '' (G ⁻¹' {0})) ∧
      proj '' S⊆⋃ i,g i '' W i := by
  intro proj G D S
  have smProj : ContDiff ℝ ∞ proj := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have localCharts (a : S) : ∃ U : Set (FourGraphSource n V X),IsOpen U ∧ a.val∈U ∧
      ∃ (W : Set (Fin D → ℝ)) (g : (Fin D → ℝ) → FourColumnFamily n V × X),
        IsOpen W ∧ ContDiffOn ℝ ∞ g W ∧ g '' W⊆Q∩proj '' (G ⁻¹' {0}) ∧ proj '' (S∩U)⊆g '' W := by
    let s := a.val
    obtain ⟨zero,hx,hQ,reg⟩ := a.property
    let B i := (energyColumnEquiv (V := V)).symm (s.1 i)
    have he (i) : fourEnergyColumns (B i)=s.1 i := (energyColumnEquiv (V := V)).apply_symm_apply (s.1 i)
    have hs : (((fun i => fourEnergyColumns (B i)),s.2.1,s.2.2) : FourGraphSource n V X)=s :=
      Prod.ext (funext he) rfl
    have energy i : ‖fourEnergyColumns (B i)‖^2=(R i)^2 := by
      have eq := congrFun (congrArg Prod.fst zero) i
      change inner ℝ (s.1 i) (s.1 i)-(R i)^2=0 at eq
      rw [he,← real_inner_self_eq_norm_sq]
      exact sub_eq_zero.mp eq
    have first : dualEntries w (scalarIncidenceVariation (row s.2.1) (l s.2.1) (r s.2.1) B)+add s.2.1=0 := by
      have eq := congrArg (fun v : (OldLine n → ℝ) × (Fin w → ℝ) × Matrix (Fin h) (Fin 2) ℝ => v.2.1) zero
      ext k
      have ev := congrFun eq k
      change (∑ i,row s.2.1 i (Pi.single k 1) * inner ℝ (l s.2.1) (energyColumnOperator (s.1 i) (r s.2.1 i)))+add s.2.1 k=0 at ev
      simpa only [← he,energyColumnOperator_apply,Pi.add_apply,Pi.zero_apply,dualEntries_apply,scalarIncidenceVariation_apply] using ev
    have ker : fourKernelPlaneRead b (completeFirstPivot u).choose s.2.2 (B j)=0 :=
      congrArg (fun v : (OldLine n → ℝ) × (Fin w → ℝ) × Matrix (Fin h) (Fin 2) ℝ => v.2.2) zero
    have regular : w=0 ∨ ∃ (k : ℕ) (κ : ℝ),k≤Fintype.card (OldLine n)-1 ∧ 0<κ ∧
        (∀ t : Finset (OldLine n),t.card=k → ∀ v,κ*‖v‖^2≤∑ i∈t,(row s.2.1 i v)^2) ∧
        ∀ i,i≠j → heightRieszColumns (l s.2.1) (r s.2.1 i)∉Submodule.span ℝ {fourEnergyColumns (B i)} := by
      simpa only [he] using reg
    have charts := fourKernelPlane_local_chart_at R hR row l r add O ho hrow hl hr hd j b B s.2.1
      hx energy first u s.2.2 ker regular
    dsimp only at charts
    rw [hs] at charts
    obtain ⟨dim,U,W,g,hU,hsU,hW,h0,smooth,img⟩ := charts
    let K := (fderiv ℝ G s).ker
    have dim' : Module.finrank ℝ (Fin D → ℝ)=Module.finrank ℝ K := by
      rw [Module.finrank_fin_fun]
      dsimp only [D]
      change Module.finrank ℝ K + _ + _ + _ = _ at dim
      omega
    let c := ContinuousLinearEquiv.ofFinrankEq dim'
    let W' := W ∩ (fun y => proj (g y)) ⁻¹' Q
    have smooth' := smProj.comp_contDiffOn smooth
    have hW' : IsOpen W' := smooth'.continuousOn.isOpen_inter_preimage hW hq
    refine ⟨U,hU,hsU,c ⁻¹' W',fun y => proj (g (c y)),hW'.preimage c.continuous,
      (smooth'.mono inter_subset_left).comp c.contDiff.contDiffOn (mapsTo_preimage _ _),?_,?_⟩
    · rintro _ ⟨y,⟨hy,hQ⟩,rfl⟩
      have him : g (c y)∈U∩G ⁻¹' {0} := by rw [← img]; exact mem_image_of_mem _ hy
      exact ⟨hQ,g (c y),him.2,rfl⟩
    · rintro _ ⟨s',⟨good,hn⟩,rfl⟩
      have src : s'∈g '' W := by rw [img]; exact ⟨hn,good.1⟩
      obtain ⟨v,hv,eq⟩ := src
      refine ⟨c.symm v,?_,?_⟩
      · change c (c.symm v)∈W'
        rw [c.apply_symm_apply]
        refine ⟨hv,?_⟩
        change proj (g v) ∈ Q
        rw [eq]
        exact good.2.2.1
      · change proj (g (c (c.symm v))) = proj s'
        rw [c.apply_symm_apply,eq]
  choose U hU hu W g hW hg hEq hCover using localCharts
  have cover : S⊆⋃ a : S,U a := fun s hs => mem_iUnion.mpr ⟨⟨s,hs⟩,hu ⟨s,hs⟩⟩
  let euclid : FourGraphSource n V X ≃L[ℝ] (Fin (Module.finrank ℝ (FourGraphSource n V X)) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun])
  letI : SecondCountableTopology (FourGraphSource n V X) := euclid.toHomeomorph.secondCountableTopology
  obtain ⟨t,ht,hsub⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U hU cover
  refine ⟨t,ht,fun i => W i.val,fun i => g i.val,fun i => ⟨hW _,hg _,hEq _⟩,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨i,hit,hi⟩ := mem_iUnion₂.mp (hsub hs)
  exact mem_iUnion.mpr ⟨⟨i,hit⟩,hCover i ⟨s,⟨hs,hi⟩,rfl⟩⟩

end SmoothCharts

#print axioms countable_low_rank_energy_charts
#print axioms fourKernelPlane_local_chart
#print axioms rank_two_has_fourKernelPlane
#print axioms fourKernelPlaneRead_tangent_onto
#print axioms retained_fourKernelPlane_onto
end CriticalEmbedding.Coefficients.FlagStarRows
