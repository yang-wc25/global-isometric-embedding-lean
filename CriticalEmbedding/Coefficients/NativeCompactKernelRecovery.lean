import CriticalEmbedding.SignedPencils.P04.NormalizedStressTransport
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Uniform surjectivity and recovery of unit kernel vectors over compact
families of full rows, including normalization in the prescribed metric. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1 CriticalEmbedding.SignedPencils.P04
open scoped Classical Topology

section UnitKernelTransport

variable {S₁ N₁ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁]
  [FiniteDimensional ℝ S₁] [NormedAddCommGroup N₁] [InnerProductSpace ℝ N₁] [FiniteDimensional ℝ N₁]

/-- One radius keeps the full row surjective and recovers every unit kernel
vector at its original nominal row. The same pivot neighborhood supplies both
conclusions, including when the compact family is empty. -/
theorem compact_full_rank_and_kernel_sphere_approximation
    (K : Set (S₁→L[ℝ] N₁)) (compact : IsCompact K) (onto : ∀ C∈K,Surjective C)
    (ε₁ : ℝ) (pos : 0<ε₁) :
    ∃ δ₁>0,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ →
      Surjective F ∧ ∀ v∈F.ker,‖v‖=1 → ∃ u∈C.ker,‖u‖=1 ∧ ‖v-u‖<ε₁ := by
  classical
  let V (i : K) : Set (S₁→L[ℝ] N₁) :=
    {A | Surjective A ∧ (rankQBlockA i.val A).IsInvertible ∧
      ∀ σ : i.val.ker,‖σ‖=1 → ‖normalizedStressGraph i.val A σ-(σ:S₁)‖<ε₁/2}
  have patch (i : K) : V i ∈ 𝓝 i.val := by
    have hi : (rankQBlockA i.val i.val).IsInvertible := by
      rw [rankQBlockA_self]
      exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
    have piv := ((rankQBlockA_contDiff i.val).continuous.continuousAt (x:=i.val)).tendsto.eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hi)
    have sur : ∀ᶠ A in 𝓝 i.val, Surjective (A : S₁ →L[ℝ] N₁) :=
      CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds (onto i.val i.property)
    exact sur.and (piv.and (normalizedStressGraph_uniform_near_self i.val (half_pos pos)))
  have cover : K⊆⋃ i : K,interior (V i) := by
    intro C hC
    exact mem_iUnion.mpr ⟨⟨C,hC⟩,mem_interior_iff_mem_nhds.mpr (patch ⟨C,hC⟩)⟩
  obtain ⟨δ,hδ,sub⟩ := lebesgue_number_lemma_of_metric compact
    (fun i : K => (isOpen_interior : IsOpen (interior (V i)))) cover
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro C hC F close
  obtain ⟨i,inside⟩ := sub C hC
  have both : Metric.ball C δ ⊆ V i := inside.trans interior_subset
  have nearF : F∈Metric.ball C δ := Metric.mem_ball.mpr
    ((show dist F C≤δ/2 by simpa only [dist_eq_norm] using close).trans_lt (half_lt_self hδ))
  obtain ⟨full,hFc,fc⟩ := both nearF
  obtain ⟨_,hCc,cc⟩ := both (Metric.mem_ball_self hδ)
  refine ⟨full,?_⟩
  intro v hv unit
  obtain ⟨s,hs,eqv⟩ := normalizedStressGraph_surjective i.val F hFc v hv unit
  let u := normalizedStressGraph i.val C s
  have nz : s≠0 := by
    intro z
    rw [z,norm_zero] at hs
    exact zero_ne_one hs
  refine ⟨u,normalizedStressGraph_mem i.val C (onto i.val i.property) hCc s,
    normalizedStressGraph_norm i.val C nz,?_⟩
  have dv : ‖v-(s:S₁)‖<ε₁/2 := by rw [←eqv]; exact fc s hs
  have du : ‖(s:S₁)-u‖<ε₁/2 := by rw [norm_sub_rev]; exact cc s hs
  calc
    ‖v-u‖ ≤ ‖v-(s:S₁)‖+‖(s:S₁)-u‖ := by simpa only [dist_eq_norm] using dist_triangle v (s:S₁) u
    _ < ε₁/2+ε₁/2 := add_lt_add dv du
    _ = ε₁ := add_halves _

/-- A single perturbation radius stays in the open set of surjective shapes
on the whole compact family. It also applies when that family is empty. -/
theorem compact_full_row_rank_radius (K : Set (S₁→L[ℝ] N₁)) (compact : IsCompact K)
    (onto : ∀ C∈K,Surjective C) :
    ∃ δ₁>0,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ → Surjective F := by
  obtain ⟨δ,hδ,paid⟩ := compact_full_rank_and_kernel_sphere_approximation K compact onto 1 zero_lt_one
  exact ⟨δ,hδ,fun C hC F close => (paid C hC F close).1⟩

/-- Uniform comparison of two kernels around a compact family of surjections.
The returned vector lies in the kernel at the requested nominal parameter. -/
theorem compact_kernel_sphere_approximation
    (K : Set (S₁→L[ℝ] N₁)) (compact : IsCompact K) (onto : ∀ C∈K,Surjective C)
    (ε₁ : ℝ) (pos : 0<ε₁) :
    ∃ δ₁>0,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ → ∀ v∈F.ker,‖v‖=1 →
      ∃ u∈C.ker,‖u‖=1 ∧ ‖v-u‖<ε₁ := by
  obtain ⟨δ,hδ,paid⟩ := compact_full_rank_and_kernel_sphere_approximation K compact onto ε₁ pos
  exact ⟨δ,hδ,fun C hC F close => (paid C hC F close).2⟩

/-- Radial normalization in a varying prescribed metric. The Euclidean
unit direction is the argument of the Schur graph, while the returned
vector has energy one in the metric at the same material base. -/
def energyUnitRadial {X : Type*} (energy : X×S₁→ℝ) (x : X) (v : S₁) : S₁ :=
  (Real.sqrt (energy (x,v)))⁻¹ • v

theorem energyUnitRadial_one {X : Type*} (energy : X×S₁→ℝ) (x : X) (v : S₁)
    (pos : 0<energy (x,v)) (scale : ∀ r : ℝ,energy (x,r • v)=r*r*energy (x,v)) :
    energy (x,energyUnitRadial energy x v)=1 := by
  let a := Real.sqrt (energy (x,v))
  have ha : a≠0 := (Real.sqrt_pos.mpr pos).ne'
  have sq : a^2=energy (x,v) := Real.sq_sqrt pos.le
  change energy (x,a⁻¹ • v)=1
  rw [scale,←sq]
  field_simp [ha]

private theorem energyUnitRadial_recover {X : Type*} (energy : X×S₁→ℝ) (x : X) (v : S₁)
    (nz : v≠0) (unit : energy (x,v)=1)
    (scale : ∀ r : ℝ,energy (x,r • v)=r*r*energy (x,v)) :
    energyUnitRadial energy x (‖v‖⁻¹ • v)=v := by
  have normpos := norm_pos_iff.mpr nz
  have sc : Real.sqrt (energy (x,‖v‖⁻¹ • v))=‖v‖⁻¹ := by
    rw [scale,unit,mul_one,←sq,Real.sqrt_sq (inv_nonneg.mpr normpos.le)]
  change (Real.sqrt (energy (x,‖v‖⁻¹ • v)))⁻¹ • (‖v‖⁻¹ • v)=v
  rw [sc,inv_inv,smul_smul,mul_inv_cancel₀ normpos.ne',one_smul]

/-- The same earlier radius gives full row rank and recovery in the varying
prescribed metric. Rank remains available even when the material set is empty. -/
theorem compact_full_rank_and_energy_kernel_approximation
    {X : Type*} [PseudoMetricSpace X] (B : Set X) (compact : IsCompact B)
    (K : Set (S₁→L[ℝ] N₁)) (compactK : IsCompact K) (onto : ∀ C∈K,Surjective C)
    (energy : X×S₁→ℝ) (co : ContinuousOn energy (B ×ˢ univ))
    (positive : ∀ x∈B,∀ v : S₁,v≠0 → 0<energy (x,v))
    (scale : ∀ x∈B,∀ (v : S₁) (r : ℝ),energy (x,r • v)=r*r*energy (x,v))
    (ε₁ : ℝ) (pos : 0<ε₁) :
    ∃ δ₁>0,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ →
      Surjective F ∧ ∀ x∈B,∀ v∈F.ker,energy (x,v)=1 →
        ∃ u∈C.ker,energy (x,u)=1 ∧ ‖v-u‖<ε₁ := by
  let U := B ×ˢ Metric.sphere (0:S₁) 1
  have kc : IsCompact U := compact.prod (isCompact_sphere _ _)
  have epos (w : X×S₁) (hw : w∈U) : 0<energy w := by
    apply positive w.1 hw.1 w.2
    intro z
    have unit := mem_sphere_zero_iff_norm.mp hw.2
    rw [z,norm_zero] at unit
    exact zero_ne_one unit
  have radial : ContinuousOn (fun w : X×S₁ => energyUnitRadial energy w.1 w.2) U := by
    have econt : ContinuousOn energy U := co.mono (fun w h => ⟨h.1,mem_univ _⟩)
    exact (econt.sqrt.inv₀ (fun w h => (Real.sqrt_pos.mpr (epos w h)).ne')).smul continuous_snd.continuousOn
  have uc := kc.uniformContinuousOn_of_continuous radial
  obtain ⟨η,hη,transfer⟩ := Metric.uniformContinuousOn_iff.mp uc ε₁ pos
  obtain ⟨δ,hδ,paid⟩ := compact_full_rank_and_kernel_sphere_approximation K compactK onto η hη
  refine ⟨δ,hδ,?_⟩
  intro C hC F close
  obtain ⟨full,«near»⟩ := paid C hC F close
  refine ⟨full,?_⟩
  intro x hx v hv unit
  have nz : v≠0 := by
    rintro rfl
    have hz := scale x hx 0 0
    simp only [zero_smul,zero_mul] at hz
    exact zero_ne_one (hz.symm.trans unit)
  let v₁ := ‖v‖⁻¹ • v
  have vu : ‖v₁‖=1 := norm_smul_inv_norm nz
  obtain ⟨u,hu,uu,dist⟩ := «near» v₁ (F.ker.smul_mem _ hv) vu
  let u₁ := energyUnitRadial energy x u
  have live : 0<energy (x,u) := epos (x,u) ⟨hx,mem_sphere_zero_iff_norm.mpr uu⟩
  refine ⟨u₁,C.ker.smul_mem _ hu,energyUnitRadial_one energy x u live (scale x hx u),?_⟩
  have vd : _root_.Dist.dist (x,v₁) (x,u)<η := by
    change max (_root_.Dist.dist x x) (_root_.Dist.dist v₁ u)<η
    rw [dist_self,max_eq_right (dist_nonneg:0≤_root_.Dist.dist v₁ u),dist_eq_norm]
    exact dist
  have final := transfer (x,v₁) ⟨hx,mem_sphere_zero_iff_norm.mpr vu⟩ (x,u)
    ⟨hx,mem_sphere_zero_iff_norm.mpr uu⟩ vd
  change _root_.Dist.dist (energyUnitRadial energy x v₁) u₁<ε₁ at final
  rw [energyUnitRadial_recover energy x v nz unit (scale x hx v),dist_eq_norm] at final
  exact final

/-- The uniform stress radius remains valid with the varying original
metric at a fixed material point, for every direction of the perturbed
kernel. No basis of either kernel varies in this statement. -/
theorem compact_energy_kernel_approximation
    {X : Type*} [PseudoMetricSpace X] (B : Set X) (compact : IsCompact B)
    (K : Set (S₁→L[ℝ] N₁)) (compactK : IsCompact K) (onto : ∀ C∈K,Surjective C)
    (energy : X×S₁→ℝ) (co : ContinuousOn energy (B ×ˢ univ))
    (positive : ∀ x∈B,∀ v : S₁,v≠0 → 0<energy (x,v))
    (scale : ∀ x∈B,∀ (v : S₁) (r : ℝ),energy (x,r • v)=r*r*energy (x,v))
    (ε₁ : ℝ) (pos : 0<ε₁) :
    ∃ δ₁>0,∀ x∈B,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ → ∀ v∈F.ker,energy (x,v)=1 →
      ∃ u∈C.ker,energy (x,u)=1 ∧ ‖v-u‖<ε₁ := by
  obtain ⟨δ,hδ,paid⟩ := compact_full_rank_and_energy_kernel_approximation
    B compact K compactK onto energy co positive scale ε₁ pos
  exact ⟨δ,hδ,fun x hx C hC F close => (paid C hC F close).2 x hx⟩

#print axioms compact_full_rank_and_kernel_sphere_approximation
#print axioms compact_full_row_rank_radius
#print axioms compact_kernel_sphere_approximation
#print axioms energyUnitRadial_one
#print axioms compact_full_rank_and_energy_kernel_approximation
#print axioms compact_energy_kernel_approximation

end UnitKernelTransport

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
