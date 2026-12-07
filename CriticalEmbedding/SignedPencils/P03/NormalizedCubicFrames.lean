import CriticalEmbedding.SignedPencils.P03.NormalFrameNormalization
import CriticalEmbedding.SignedPencils.P03.WeakNormalGram
import CriticalEmbedding.SignedPencils.P04.CubicSphereSubmersion

/-!
# Normalize the physical right pairs without spending any cubic columns

Changing a right pair acts on the position index of every cubic column
by the same invertible map, including at masked labels. Across groups it
preserves the span of the entire weak family and its cardinality. The
resulting normalized physical pairs therefore enter the finite sphere
submersion with their original joint and groupwise ranks.
-/

noncomputable section
open Module Submodule Filter
open CriticalEmbedding.Stress CriticalEmbedding.SignedPencils.P04
open scoped Topology InnerProductSpace Matrix.Norms.Elementwise ContDiff

namespace CriticalEmbedding.SignedPencils.P03

variable {n : ℕ}

private theorem synthesis_reframe {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (v : Fin n → Y) (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    Fintype.linearCombination ℝ (reframe v A) =
      (Fintype.linearCombination ℝ v).comp A.toLinearMap := by
  apply (Pi.basisFun ℝ (Fin n)).ext
  intro i
  simp only [Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, reframe]

private def reframeLinear {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) : (Fin n → Y) →ₗ[ℝ] (Fin n → Y) where
  toFun v := reframe v A
  map_add' v w := by
    funext i
    simp [reframe, Fintype.linearCombination_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext i
    simp only [reframe, Fintype.linearCombination_apply, Pi.smul_apply, RingHom.id_apply,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private theorem reframeLinear_surjective {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    Function.Surjective (reframeLinear (Y := Y) A) := by
  intro v
  refine ⟨reframe v A.symm, funext fun i => ?_⟩
  change Fintype.linearCombination ℝ (reframe v A.symm) (A (Pi.single i 1)) = v i
  rw [synthesis_reframe, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    A.symm_apply_apply, Fintype.linearCombination_apply_single, one_smul]

private theorem read_reframe {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (L : Y →ₗ[ℝ] Z) (v : Fin n → Y) (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    L ∘ reframe v A = reframe (L ∘ v) A := by
  funext i
  simp [reframe, Fintype.linearCombination_apply, Function.comp_def]

private theorem joint_span_le_of_group_span_le {G Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (v w : G → Fin n → Y)
    (h : ∀ g, span ℝ (Set.range (v g)) ≤ span ℝ (Set.range (w g))) :
    span ℝ (Set.range (fun i : G × Fin n => v i.1 i.2)) ≤
      span ℝ (Set.range (fun i : G × Fin n => w i.1 i.2)) := by
  apply span_le.mpr
  rintro _ ⟨⟨g,i⟩, rfl⟩
  have hs : Set.range (w g) ⊆ Set.range (fun i : G × Fin n => w i.1 i.2) := by
    rintro _ ⟨k,rfl⟩
    exact ⟨(g,k), rfl⟩
  exact span_mono hs (h g (subset_span ⟨i,rfl⟩))

private theorem joint_linearIndependent_reframe {G Y : Type*} [Fintype G] [AddCommGroup Y] [Module ℝ Y]
    (v : G → Fin n → Y) (hv : LinearIndependent ℝ (fun i : G × Fin n => v i.1 i.2))
    (A : G → (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    LinearIndependent ℝ (fun i : G × Fin n => reframe (v i.1) (A i.1) i.2) := by
  let w := fun g => reframe (v g) (A g)
  have hg (g) : span ℝ (Set.range (w g)) = span ℝ (Set.range (v g)) :=
    span_reframe (v g) (A g)
  have hspan := le_antisymm (joint_span_le_of_group_span_le w v fun g => (hg g).le)
    (joint_span_le_of_group_span_le v w fun g => (hg g).ge)
  let F := Fintype.linearCombination ℝ (fun i : G × Fin n => w i.1 i.2)
  have hdim : finrank ℝ F.range = Fintype.card (G × Fin n) := by
    rw [show F.range = span ℝ (Set.range (fun i : G × Fin n => w i.1 i.2)) from
      Fintype.range_linearCombination ℝ _, hspan]
    exact finrank_span_eq_card hv
  have hnull := F.finrank_range_add_finrank_ker
  have hsource : finrank ℝ (G × Fin n → ℝ) = Fintype.card (G × Fin n) := by simp
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (show finrank ℝ F.ker = 0 by omega))

variable {X E N G J κ : Type*} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup N] [InnerProductSpace ℝ N]
  [Fintype G] [Fintype J]

private theorem cubicColumn_reframe
    (V : Submodule ℝ X) (b : Fin 2 → V) (Q : κ → LinearMap.BilinForm ℝ X) (β : X)
    (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) :
    markedCubicColumn Q (fun i => V.subtype (reframe b A i)) β =
      reframeLinear A (markedCubicColumn Q (fun i => (b i : X)) β) := by
  let L : V →ₗ[ℝ] Matrix κ κ ℝ :=
    LinearMap.pi fun c => LinearMap.pi fun a => (Q a β β) • ((Q c β).comp V.subtype)
  have h (z : Fin 2 → V) : markedCubicColumn Q (fun i => (z i : X)) β = L ∘ z := by
    funext i c a
    exact mul_comm _ _
  exact (h (reframe b A)).trans ((read_reframe L b A).trans
    (congrArg (reframeLinear A) (h b).symm))

/-- The original true-normal map elects the orthonormal pair in each group.
All joint weak functionals and all masked cubic columns are then read on
those very pairs. -/
theorem exists_normalized_cubic_frames
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
    (u : G → X) (b : (g : G) → Fin 2 → SignedPencilScratch.rightAt W C (u g))
    (Q : G → κ → LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (hweak : LinearIndependent ℝ (fun i : G × Fin 2 =>
      SignedPencilScratch.weakReading W C hC (u i.1) (b i.1 i.2)))
    (hspan : ∀ g, span ℝ (Set.range (fun j =>
      mask j • markedCubicColumn (Q g) (fun ν => (b g ν : X)) (β j))) = ⊤)
    (B : W →ₗ[ℝ] N) (P : (g : G) → SignedPencilScratch.rightAt W C (u g) →ₗ[ℝ] N)
    (he : ∀ g ν q, ⟪P g (b g ν), B q⟫_ℝ = (q : LinearMap.BilinForm ℝ X) (u g) (b g ν)) :
    ∃ A : G → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
      let v := fun g => reframe (b g) (A g)
      (∀ g, Orthonormal ℝ (P g ∘ v g)) ∧
      LinearIndependent ℝ (fun i : G × Fin 2 =>
        SignedPencilScratch.weakReading W C hC (u i.1) (v i.1 i.2)) ∧
      ∀ g, span ℝ (Set.range (fun j =>
        mask j • markedCubicColumn (Q g) (fun ν => (v g ν : X)) (β j))) = ⊤ := by
  classical
  let Λ (g : G) := SignedPencilScratch.weakReading W C hC (u g)
  have hi (g : G) : LinearIndependent ℝ (P g ∘ b g) := by
    have hg : LinearIndependent ℝ (fun ν => Λ g (b g ν)) :=
      hweak.comp (fun ν => (g,ν)) fun _ _ e => congrArg Prod.snd e
    exact physicalNormals_linearIndependent W C hC (u g) (b g) ⊥
      (hg.map' (⊥ : Submodule ℝ (Module.Dual ℝ E)).mkQ (by simp)) B (P g ∘ b g) (he g)
  choose A hA _hAspan using fun g => exists_normalizing_reframe (P g) (b g) (hi g)
  refine ⟨A, hA, ?_, ?_⟩
  · have h := joint_linearIndependent_reframe (fun g ν => Λ g (b g ν)) hweak A
    have heq : (fun i : G × Fin 2 => Λ i.1 (reframe (b i.1) (A i.1) i.2)) =
        fun i : G × Fin 2 => reframe (fun ν => Λ i.1 (b i.1 ν)) (A i.1) i.2 := by
      funext i
      exact congrFun (read_reframe (Λ i.1) (b i.1) (A i.1)) i.2
    exact heq.symm ▸ h
  · intro g
    let F : (Fin 2 → Matrix κ κ ℝ) →ₗ[ℝ] (Fin 2 → Matrix κ κ ℝ) := reframeLinear (A g)
    let old (j : J) := mask j • markedCubicColumn (Q g) (fun ν => (b g ν : X)) (β j)
    have hcol (j : J) : mask j • markedCubicColumn (Q g)
        (fun ν => (SignedPencilScratch.rightAt W C (u g)).subtype (reframe (b g) (A g) ν)) (β j) = F (old j) := by
      rw [cubicColumn_reframe]
      exact (map_smul F (mask j) _).symm
    have hcols := congrArg (fun f : J → Fin 2 → Matrix κ κ ℝ => span ℝ (Set.range f)) (funext hcol)
    have hold : span ℝ (Set.range old) = ⊤ := hspan g
    apply hcols.trans
    rw [show (Set.range (fun j => F (old j))) = F '' Set.range old from Set.range_comp F old]
    rw [← Submodule.map_span, hold, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (reframeLinear_surjective (A g))

/-- Feed the normalized pairs directly into the actual hemisphere family.
The energy chart and its onto derivative use the same right vectors as
the orthonormal full physical normals. -/
theorem normalized_physical_cubic_sphere_submersion [FiniteDimensional ℝ E] [Fintype κ]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
    (u : G → X) (b : (g : G) → Fin 2 → SignedPencilScratch.rightAt W C (u g))
    (Q : G → κ → LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (hweak : LinearIndependent ℝ (fun i : G × Fin 2 =>
      SignedPencilScratch.weakReading W C hC (u i.1) (b i.1 i.2)))
    (hspan : ∀ g, span ℝ (Set.range (fun j =>
      mask j • markedCubicColumn (Q g) (fun ν => (b g ν : X)) (β j))) = ⊤)
    (B : W →ₗ[ℝ] N) (P : (g : G) → SignedPencilScratch.rightAt W C (u g) →ₗ[ℝ] N)
    (he : ∀ g ν q, ⟪P g (b g ν), B q⟫_ℝ = (q : LinearMap.BilinForm ℝ X) (u g) (b g ν))
    (A : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (hrank : ∀ j, 3 ≤ finrank ℝ (A j).range)
    (T : J → EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (θ : J → Real.Angle)
    (R : J → ℝ) (hR : ∀ j, 0 < R j) (henergy : ∀ j, ‖fourEnergyColumns (A j)‖ = R j)
    (held : (J → E) → G × Fin 2 → Fin 2 → Matrix κ κ ℝ) (hh : ContDiff ℝ ∞ held) :
    ∃ V : G → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
      let v := fun g => reframe (b g) (V g)
      let family := cubicSphereFamily A R
      let x := fun j => T j (fourHarmonicColumn (θ j))
      let dx := fun j => T j (fourHarmonicVelocity (θ j))
      let Λ := fun i : G × Fin 2 => SignedPencilScratch.weakReading W C hC (u i.1) (v i.1 i.2)
      let col := fun g j => mask j • markedCubicColumn (Q g) (fun ν => (v g ν : X)) (β j)
      let raw := fun p => jointCubicReadings x dx Λ col (family p)
      let observed := fun p => ((raw p).1, held (raw p).1 + (raw p).2)
      (∀ g, Orthonormal ℝ (P g ∘ v g)) ∧ LinearIndependent ℝ Λ ∧
        (∀ g, span ℝ (Set.range (col g)) = ⊤) ∧ (∀ j, family 0 j = fourEnergyColumns (A j)) ∧
        (∀ p j, ‖family p j‖ = R j ∧ 0 < ⟪fourEnergyColumns (A j), family p j⟫_ℝ) ∧
        ContDiff ℝ ∞ observed ∧ Function.Surjective (fderiv ℝ observed 0) ∧
        ∀ᶠ p in 𝓝 0, Function.Surjective (fderiv ℝ observed p) := by
  obtain ⟨V, hV, hlin, hcol⟩ :=
    exists_normalized_cubic_frames W C hC u b Q β mask hweak hspan B P he
  let v := fun g => reframe (b g) (V g)
  exact ⟨V, hV, hlin, hcol,
    physical_cubic_sphere_submersion W C hC u v Q β mask hlin hcol A hrank T θ R hR henergy held hh⟩

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.exists_normalized_cubic_frames
#print axioms CriticalEmbedding.SignedPencils.P03.normalized_physical_cubic_sphere_submersion
