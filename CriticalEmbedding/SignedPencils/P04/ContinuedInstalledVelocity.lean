import CriticalEmbedding.SignedPencils.P04.GlobalSprayCubicDifferential
import CriticalEmbedding.SignedPencils.P04.PhysicalShapePhaseWindow
import CriticalEmbedding.SignedPencils.P04.MovingAngularTransversality

/-! # Continue every elected stress before taking the velocity derivative

The same zero Schur equation in the tested angular slice preserves corank
96 and transports the entire left basis and the two original right vectors.
The target reads the full varying shape and its held plus residual jet at
these actual angles and stresses. Its restriction to the central value
slice is calculated from the original rows.
-/
noncomputable section
open Set Filter Topology Module Submodule Matrix GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Stress CriticalEmbedding.ThirdBatch06 SignedPencilScratch
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open scoped Matrix.Norms.Elementwise ContDiff InnerProductSpace BigOperators

namespace CriticalEmbedding.SignedPencils.P04

variable {X S F Y I ι G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype I] [Fintype ι] [DecidableEq ι]

private def residualVelocityOperator (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : I → StrongDual ℝ X) (mask : I → ℝ) (inj : Y →L[ℝ] F) :
    (I → Y) →L[ℝ] (X →L[ℝ] S →L[ℝ] F) :=
  LinearMap.toContinuousLinearMap {
    toFun := residualShapeDerivative j β mask inj
    map_add' := by
      intro u v
      apply ContinuousLinearMap.ext; intro x; apply ContinuousLinearMap.ext; intro q
      simp [residualShapeDerivative,ContinuousLinearMap.sum_apply,smul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro c u
      apply ContinuousLinearMap.ext; intro x; apply ContinuousLinearMap.ext; intro q
      simp only [residualShapeDerivative,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply,Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [smul_smul]
      congr 1 <;> ring }

private theorem structured_physical_columns_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (tab : Z → Fin 2 → Matrix ι (Fin 96) ℝ × Matrix ι (Fin 96) ℝ) (z : Z)
    (ha : ∀ ν, ContDiffAt ℝ ∞ (fun y => (tab y ν).1) z)
    (hf : ∀ ν, ContDiffAt ℝ ∞ (fun y => (tab y ν).2) z) :
    ContDiffAt ℝ ∞ (fun y => physicalCubicTarget (columnsOfRealImag (tab y 0).1 (tab y 1).1)
      (columnsOfRealImag (tab y 0).2 (tab y 1).2)) z := by
  let raw := fun y ν μ => (tab y ν).1.transpose * (tab y μ).2
  have hs : ContDiffAt ℝ ∞ raw z := by
    apply contDiffAt_pi.mpr; intro ν; apply contDiffAt_pi.mpr; intro μ
    apply contDiffAt_pi.mpr; intro i; apply contDiffAt_pi.mpr; intro k
    exact ContDiffAt.sum fun a _ => ((contDiffAt_pi.mp (contDiffAt_pi.mp (ha ν) a) i)).mul
      (contDiffAt_pi.mp (contDiffAt_pi.mp (hf μ) a) k)
  have he (y) : cubicStructuredReading (raw y) = physicalCubicTarget (columnsOfRealImag (tab y 0).1 (tab y 1).1)
      (columnsOfRealImag (tab y 0).2 (tab y 1).2) := by
    apply cubicStructuredReading_physical
    rw [← contractionReadings_physical (tab y 0).1 (tab y 1).1 (tab y 0).2 (tab y 1).2]
    apply congrArg contractionReadings
    funext ν μ
    fin_cases ν <;> fin_cases μ <;> rfl
  rw [← funext he]
  exact cubicStructuredReading.contDiff.contDiffAt.comp z hs

/-- The columns are evaluated on the entire supplied shape jet at its own
transported high point. -/
def markedShapeJetColumns (j : S ≃ₗ[ℝ] SymmetricSquare X) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ X) (ξ : (S →L[ℝ] F) → G → StrongDual ℝ X)
    (right : (S →L[ℝ] F) → G → Fin 2 → StrongDual ℝ X)
    (left : (S →L[ℝ] F) → G → Fin 96 → S) (z : (S →L[ℝ] F) × (X →L[ℝ] S →L[ℝ] F)) (g : G) :
    Matrix ι (Fin 96) ℂ × Matrix ι (Fin 96) ℂ :=
  let tab := fun ν => fullShapeJetTableFor j metric e z (ξ z.1 g) (right z.1 g ν) (left z.1 g)
  (columnsOfRealImag (tab 0).1 (tab 1).1,columnsOfRealImag (tab 0).2 (tab 1).2)

theorem markedShapeJetColumns_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ X)
    (ξ : (S →L[ℝ] F) → G → StrongDual ℝ X) (right : (S →L[ℝ] F) → G → Fin 2 → StrongDual ℝ X)
    (left : (S →L[ℝ] F) → G → Fin 96 → S) (c : Z → S →L[ℝ] F) (d : Z → X →L[ℝ] S →L[ℝ] F)
    (z : Z) (g : G) (hc : ContDiffAt ℝ ∞ c z) (hd : ContDiffAt ℝ ∞ d z) (hon : Function.Surjective (c z))
    (hξ : ContDiffAt ℝ ∞ (fun C => ξ C g) (c z)) (hr : ∀ ν, ContDiffAt ℝ ∞ (fun C => right C g ν) (c z))
    (hQ : ∀ k, ContDiffAt ℝ ∞ (fun C => left C g k) (c z)) :
    let m := fun z' => markedShapeJetColumns j metric e ξ right left (c z',d z') g
    ContDiffAt ℝ ∞ (fun z' => physicalCubicTarget (m z').1 (m z').2) z := by
  let tab := fun z' ν => fullShapeJetTableFor j metric e (c z',d z') (ξ (c z') g) (right (c z') g ν) (left (c z') g)
  have ht (ν : Fin 2) := fullShapeJetTableFor_smooth j metric hm e c d (fun z' => ξ (c z') g)
    (fun z' => right (c z') g ν) (fun z' => left (c z') g) z hon hc hd
    (hξ.comp z hc) ((hr ν).comp z hc) (fun k => (hQ k).comp z hc)
  exact structured_physical_columns_smooth tab z (fun ν => (ht ν).1) (fun ν => (ht ν).2)

def continuedVelocityColumns (j : S ≃ₗ[ℝ] SymmetricSquare X) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ X) (C : (I → Y) → S →L[ℝ] F) (held : (I → Y) → X →L[ℝ] S →L[ℝ] F)
    (β : I → StrongDual ℝ X) (mask : I → ℝ) (inj : Y →L[ℝ] F)
    (ξ : (S →L[ℝ] F) → G → StrongDual ℝ X) (right : (S →L[ℝ] F) → G → Fin 2 → StrongDual ℝ X)
    (left : (S →L[ℝ] F) → G → Fin 96 → S) (z : (I → Y) × (I → Y)) (g : G) :
    Matrix ι (Fin 96) ℂ × Matrix ι (Fin 96) ℂ :=
  markedShapeJetColumns j metric e ξ right left (C z.1,held z.1 + residualShapeDerivative j β mask inj z.2) g

variable {n : ℕ} {j : S ≃ₗ[ℝ] SymmetricSquare X} {C₀ : S →L[ℝ] F}
    {b : Basis (Fin n) ℝ (StrongDual ℝ X)} {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {R : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows j C₀ b B R)
    {hC : Function.Surjective C₀} {σ : C₀.ker} {sign : ℝ} {sheet : Set (StrongDual ℝ X)}
    {β : I → StrongDual ℝ X} {mask : I → ℝ}

theorem exists_continued_installed_velocity_columns (f : InstalledGroupFrames a hC σ sign sheet β mask)
    {D : Submodule ℝ (StrongDual ℝ X)} {l : StrongDual ℝ (StrongDual ℝ X)} {u₀ : StrongDual ℝ X}
    (patch : InstalledGroupChart j C₀ σ sign D l u₀) (hpatch : sheet ⊆ patch.carrier)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ X)
    (C : (I → Y) → S →L[ℝ] F) (held : (I → Y) → X →L[ℝ] S →L[ℝ] F)
    (val vel : I → Y) (h₀ : C val = C₀) (hc : ContDiffAt ℝ ∞ C val) (hh : ContDiffAt ℝ ∞ held val) :
    let G₀ := Fin (installedGroupCount n)
    ∃ ξ : (S →L[ℝ] F) → G₀ → StrongDual ℝ X, ∃ right : (S →L[ℝ] F) → G₀ → Fin 2 → StrongDual ℝ X,
      ∃ left : (S →L[ℝ] F) → G₀ → Fin 96 → S,
        let columns := continuedVelocityColumns j metric e C held β mask (installedResidualInclusion a) ξ right left
        let out := fun z g => physicalCubicTarget (columns z g).1 (columns z g).2
        ContDiffAt ℝ ∞ out (val,vel) ∧ (∀ w, out (val,w) = installedVelocityTarget a metric e f (held val) w) ∧
          ∀ᶠ (C' : S →L[ℝ] F) in 𝓝 C₀, ∀ g : G₀, Function.Surjective C' ∧
            ContDiffAt ℝ ∞ (fun c => ξ c g) C' ∧ (∀ ν, ContDiffAt ℝ ∞ (fun c => right c g ν) C') ∧
            (∀ k, ContDiffAt ℝ ∞ (fun c => left c g k) C') ∧
            finrank ℝ (mixedStressPencil j C' (ξ C' g)).ker = 96 ∧
            0 < sign * mixedStressCovector j (ξ C' g) (ξ C' g) (rankQKernelGraph C₀ C' σ) ∧
            (∀ ν, mixedStressPencil j C' (ξ C' g) (right C' g ν) = 0) ∧
            (∀ k, left C' g k ∈ C'.ker ∧ ∀ v, mixedStressCovector j (ξ C' g) v (left C' g k) = 0) ∧
            LinearIndependent ℝ (right C' g) ∧ LinearIndependent ℝ (left C' g) ∧
            let T := mixedStressRieszPencil j C' (ξ C' g)
            Function.Surjective ((rankQNormalBlock T).comp ((mixedStressRieszPencil j C').comp (materialChartTangent D l).subtypeL)) ∧
            Function.Surjective ((rankQNormalBlock T).comp (mixedStressRieszPencil j C')) := by
  classical
  intro G₀
  let cut := (materialChartTangent D l).subtypeL
  let u := fun g : G₀ => (f.mark g).u
  let b₀ := fun (g : G₀) (ν : Fin 2) =>
    (⟨installedCubicRight a f g ν,by rw [mixedStressRieszPencil_ker]; exact f.right_mem g ν⟩ :
      (mixedStressRieszPencil j C₀ (u g)).ker)
  let left₀ := installedCubicLeftBasis a f
  have pt (g : G₀) := patch.materialPoint (hpatch (f.mark g).onSheet)
  choose p r Q hbase hr hQ hnear using fun g : G₀ =>
    exists_marked_frame_for_nearby_shapes j C₀ hC (u g) cut (pt g).normal (pt g).right
      (b₀ g) (left₀ g) σ sign (pt g).sign
  let ξ := fun C' g => u g + cut (p g C')
  let right := fun C' g => r g C'
  let left := fun C' g => Q g C'
  let columns := continuedVelocityColumns j metric e C held β mask (installedResidualInclusion a) ξ right left
  have hξ (g) : ξ C₀ g = u g := by simp [ξ,hbase]
  refine ⟨ξ,right,left,?_,?_,?_⟩
  · apply contDiffAt_pi.mpr
    intro g
    let O := (val,vel)
    let c := fun z : (I → Y) × (I → Y) => C z.1
    let d := fun z : (I → Y) × (I → Y) => held z.1 + residualShapeDerivative j β mask (installedResidualInclusion a) z.2
    have hloc := (hnear g).self_of_nhds
    have hshape : ContDiffAt ℝ ∞ c O := hc.comp O contDiffAt_fst
    have hd : ContDiffAt ℝ ∞ d O := (hh.comp O contDiffAt_fst).add
      ((residualVelocityOperator j β mask (installedResidualInclusion a)).contDiff.contDiffAt.comp O contDiffAt_snd)
    have hn : c O = C₀ := h₀
    exact markedShapeJetColumns_smooth j metric hm e ξ right left c d O g hshape hd
      (hn.symm ▸ hC) (hn.symm ▸ hloc.2.1) (hn.symm ▸ hloc.2.2.1) (hn.symm ▸ hloc.2.2.2.1)
  · intro w
    funext g
    have hleft (k) : left C₀ g k = ((InnerProductSpace.toDual ℝ C₀.ker).symm (installedCubicRows a f g k) : S) := by
      rw [show left C₀ g k = ((left₀ g k : C₀.ker) : S) from hQ g k]
      exact congrArg Subtype.val (reciprocalStressBasis_row _ (left₀ g) k).symm
    have hright (ν) : right C₀ g ν = (installedCubicRight a f g ν : StrongDual ℝ X) := hr g ν
    simp only [continuedVelocityColumns,markedShapeJetColumns,h₀,hξ g,show right C₀ g = _ from funext hright,
      show left C₀ g = _ from funext hleft] <;> rfl
  · apply eventually_all.mpr
    intro g
    have hc := (hnear g).self_of_nhds
    have hr₀ : LinearIndependent ℝ (right C₀ g) := by
      have hi : LinearIndependent ℝ (installedCubicRight a f g) :=
        LinearIndependent.of_comp (a.groupNormal hC (u g)) (f.normal g).linearIndependent
      rw [show right C₀ g = fun i => (installedCubicRight a f g i : StrongDual ℝ X) from funext (hr g)]
      exact hi.map' (SignedPencilScratch.rightAt (measuredHeldForms b B)
        (measuredHeldResidual b B (R.domRestrict B.ker)) (u g)).subtype
        (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))
    have hQ₀ : LinearIndependent ℝ (left C₀ g) := by
      let L := (mixedStressRieszPencil j C₀ (u g)).rangeᗮ
      let emb := C₀.ker.subtype.comp L.subtype
      rw [show left C₀ g = fun k => emb (left₀ g k) from funext (hQ g)]
      exact (left₀ g).linearIndependent.map' emb
        (LinearMap.ker_eq_bot.mpr (C₀.ker.subtype_injective.comp L.subtype_injective))
    have hrc : ContinuousAt (fun C' => right C' g) C₀ := continuousAt_pi.mpr fun i => (hc.2.2.1 i).continuousAt
    have hQc : ContinuousAt (fun C' => left C' g) C₀ := continuousAt_pi.mpr fun i => (hc.2.2.2.1 i).continuousAt
    have hpair : Tendsto (fun C' => (C',ξ C' g)) (𝓝 C₀) (𝓝 (C₀,u g)) := by
      rw [← hξ g]
      exact (continuousAt_id.prodMk hc.2.1.continuousAt).tendsto
    filter_upwards [hnear g,hrc.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hr₀),
      hQc.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hQ₀),
      hpair.eventually (eventually_actual_shape_angular_transverse j C₀ hC (u g) cut (pt g).normal)] with C' h hr' hQ' hTrans
    obtain ⟨hs,hξ',hrs,hQs,hcor,_,hsg,hR,hL⟩ := h
    exact ⟨hs,hξ',hrs,hQs,hcor,hsg,hR,hL,hr',hQ',hTrans⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_continued_installed_velocity_columns
