import CriticalEmbedding.SignedPencils.P03.FourPointKernelReconstruction

/-!
# Images in the actual Grassmann chart

Taking the image of a rectangular marked-frame matrix is smooth where
its projection on the original kernel is invertible. The Grassmann
coordinate of that image is its complementary block times the inverse
of the original-kernel block. This recovers the starting graph from
the reconstructed rows without retaining any auxiliary left frame.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Filter Set Topology SignedPencilScratch
open scoped ContDiff

section GrassmannReadout

variable (K H : Type*) [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]

/-- Read an actual algebraic operator in the finite normed coordinates
used on both sides of the Grassmann chart. -/
def grassmannCoordinateMap :
    (K →ₗ[ℝ] H) ≃ₗ[ℝ] (RealRowCoordinates K →L[ℝ] RealRowCoordinates H) :=
  ((realRowCoordinates K).arrowCongr (realRowCoordinates H)).trans LinearMap.toContinuousLinearMap

private theorem grassmannCoordinateMap_apply (f : K →ₗ[ℝ] H) (x : K) :
    grassmannCoordinateMap K H f (realRowCoordinates K x) = realRowCoordinates H (f x) := by
  change realRowCoordinates H (f ((realRowCoordinates K).symm (realRowCoordinates K x))) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem grassmannCoordinateMap_bijective {f : K →ₗ[ℝ] H} (hf : Function.Bijective f) :
    (grassmannCoordinateMap K H f).IsInvertible := by
  let e := ((realRowCoordinates K).symm.trans (LinearEquiv.ofBijective f hf)).trans (realRowCoordinates H)
  exact ⟨e.toContinuousLinearEquiv,rfl⟩

end GrassmannReadout

section GraphOfColumns

variable {A K H : Type*}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (baseK : K →ₗ[ℝ] K) (A₁ : A →ₗ[ℝ] (K →ₗ[ℝ] K))
    (baseH : K →ₗ[ℝ] H) (A₂ : A →ₗ[ℝ] (K →ₗ[ℝ] H))

private def blockK (s : RealRowCoordinates A) : RealRowCoordinates K →L[ℝ] RealRowCoordinates K :=
  grassmannCoordinateMap K K (baseK + A₁ ((realRowCoordinates A).symm s))

private def blockH (s : RealRowCoordinates A) : RealRowCoordinates K →L[ℝ] RealRowCoordinates H :=
  grassmannCoordinateMap K H (baseH + A₂ ((realRowCoordinates A).symm s))

private theorem blockK_smooth : ContDiff ℝ ∞ (blockK baseK A₁) := by
  let F := (((grassmannCoordinateMap K K).toLinearMap.comp A₁).comp
    (realRowCoordinates A).symm.toLinearMap).toContinuousLinearMap
  have eq : blockK baseK A₁ = fun s => grassmannCoordinateMap K K baseK + F s :=
    funext fun s => map_add (grassmannCoordinateMap K K) _ _
  rw [eq]
  exact contDiff_const.add F.contDiff

private theorem blockH_smooth : ContDiff ℝ ∞ (blockH baseH A₂) := by
  let F := (((grassmannCoordinateMap K H).toLinearMap.comp A₂).comp
    (realRowCoordinates A).symm.toLinearMap).toContinuousLinearMap
  have eq : blockH baseH A₂ = fun s => grassmannCoordinateMap K H baseH + F s :=
    funext fun s => map_add (grassmannCoordinateMap K H) _ _
  rw [eq]
  exact contDiff_const.add F.contDiff

/-- Dividing the two rectangular blocks is done in actual finite
coordinates. The open domain is the ordinary Grassmann frame pivot. -/
def grassmannReadDomain : Set (RealRowCoordinates A) :=
  {s | (blockK baseK A₁ s).IsInvertible}

theorem grassmannReadDomain_open : IsOpen (grassmannReadDomain baseK A₁) :=
  ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (blockK_smooth baseK A₁).continuous

def grassmannReadImage (s : RealRowCoordinates A) : RealRowCoordinates (K →ₗ[ℝ] H) :=
  realRowCoordinates (K →ₗ[ℝ] H) ((grassmannCoordinateMap K H).symm
    ((blockH baseH A₂ s).comp (blockK baseK A₁ s).inverse))

theorem grassmannReadImage_smooth :
    ContDiffOn ℝ ∞ (grassmannReadImage baseK A₁ baseH A₂) (grassmannReadDomain baseK A₁) := by
  let out := ((grassmannCoordinateMap K H).symm.trans (realRowCoordinates (K →ₗ[ℝ] H))).toContinuousLinearEquiv
  intro s hs
  have hinv := (show (blockK baseK A₁ s).IsInvertible from hs).contDiffAt_map_inverse.comp s
    (blockK_smooth baseK A₁).contDiffAt
  exact (out.contDiff.contDiffAt.comp s ((blockH_smooth baseH A₂).contDiffAt.clm_comp hinv)).contDiffWithinAt

/-- A point of the ambient frame parameter is read back as its *own*
Grassmann map whenever the two blocks parametrize that graph. -/
theorem grassmannReadImage_recovers (a : A) (g : K →ₗ[ℝ] H)
    (hsur : Function.Surjective (baseK + A₁ a))
    (hgraph : ∀ k, (baseH + A₂ a) k = g ((baseK + A₁ a) k)) :
    realRowCoordinates A a ∈ grassmannReadDomain baseK A₁ ∧
      grassmannReadImage baseK A₁ baseH A₂ (realRowCoordinates A a) = realRowCoordinates (K →ₗ[ℝ] H) g := by
  let e := realRowCoordinates A
  let d := realRowCoordinates K
  let M := baseK+A₁ a
  let N := baseH+A₂ a
  have hb : blockK baseK A₁ (e a) = grassmannCoordinateMap K K M := by
    change grassmannCoordinateMap K K (baseK+A₁ (e.symm (e a))) = _
    rw [e.symm_apply_apply]
  have hc : blockH baseH A₂ (e a) = grassmannCoordinateMap K H N := by
    change grassmannCoordinateMap K H (baseH+A₂ (e.symm (e a))) = _
    rw [e.symm_apply_apply]
  have hinv := grassmannCoordinateMap_bijective K K
    (f := M) ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := M) rfl).mpr hsur,hsur⟩
  have pivot : (blockK baseK A₁ (e a)).IsInvertible := hb.symm ▸ hinv
  refine ⟨pivot,?_⟩
  apply congrArg (realRowCoordinates (K →ₗ[ℝ] H))
  apply (grassmannCoordinateMap K H).injective
  change grassmannCoordinateMap K H ((grassmannCoordinateMap K H).symm
    ((blockH baseH A₂ (e a)).comp (blockK baseK A₁ (e a)).inverse)) = grassmannCoordinateMap K H g
  rw [LinearEquiv.apply_symm_apply,hb,hc]
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨k,hk⟩ := hsur (d.symm x)
  have he : grassmannCoordinateMap K K M (d k) = x :=
    (grassmannCoordinateMap_apply K K M k).trans ((congrArg d hk).trans (d.apply_symm_apply x))
  rw [← he,ContinuousLinearMap.comp_apply,hinv.inverse_apply_self,grassmannCoordinateMap_apply,
    grassmannCoordinateMap_apply,grassmannCoordinateMap_apply]
  exact congrArg (realRowCoordinates H) (hgraph k)

private theorem grassmannReadImage_recovers_from_maps
    (a:A) (g:K →ₗ[ℝ] H) (M:K →ₗ[ℝ] K) (N:K →ₗ[ℝ] H)
    (hm:∀ k,(baseK+A₁ a) k=M k) (hn:∀ k,(baseH+A₂ a) k=N k)
    (sur:Function.Surjective M) (graph:∀ k,N k=g (M k)) :
    realRowCoordinates A a ∈ grassmannReadDomain baseK A₁ ∧
      grassmannReadImage baseK A₁ baseH A₂ (realRowCoordinates A a)=realRowCoordinates (K →ₗ[ℝ] H) g := by
  apply grassmannReadImage_recovers baseK A₁ baseH A₂ a g
  · intro j
    obtain ⟨k,hk⟩:=sur j
    exact ⟨k,(hm k).trans hk⟩
  · intro k
    exact (hn k).trans ((graph k).trans (congrArg g (hm k).symm))

end GraphOfColumns

/-- Use the additive group extending the actual submodule monoid, including
for submodules of the marked annihilator. -/
private local instance (priority := low) imageSubspaceGroup {A : Type*}
    [AddCommMonoid A] [Module ℝ A] (S : Submodule ℝ A) : AddCommGroup S :=
  Module.addCommMonoidToAddCommGroup ℝ

section CommonKernelImage

variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (u : Fin 4 → X) (R : (i : Fin 4) → Basis (Fin r) ℝ (rightAt W C (u i)))
    (L : (i : Fin 4) → Basis (Fin r) ℝ (leftAt W C (u i)))
    (a : MarkedKernelCoordinates (fourMarkedLeft W C u L) ℝ)

abbrev FullFourKernelParameter :=
  ((k : FourCubicIndex r) → fourUnfrozenRows W C u R k.1) ×
    (a.read.ker →ₗ[ℝ] fourFreeDirections W C u R)

private def initialColumn : C.ker →ₗ[ℝ] fourRightAnnihilator W C u R :=
  C.ker.subtype.codRestrict _ (fun k => fourRightAnnihilator_contains_kernel W C u R k.property)

private def kernelBlock : fourRightAnnihilator W C u R →ₗ[ℝ] C.ker :=
  (kernelInsideFourAnnihilator W C u R).symm.toLinearMap.comp
    ((C.ker.comap (fourRightAnnihilator W C u R).subtype).projectionOnto
      (fourFreeDirections W C u R) (fourFreeDirections_isCompl W C u R))

private def complementBlock : fourRightAnnihilator W C u R →ₗ[ℝ] fourFreeDirections W C u R :=
  (fourFreeDirections W C u R).projectionOnto _ (fourFreeDirections_isCompl W C u R).symm

private theorem block_initial_kernel (k : C.ker) :
    kernelBlock W C u R (initialColumn W C u R k) = k := by
  let e := kernelInsideFourAnnihilator W C u R
  change e.symm ((C.ker.comap (fourRightAnnihilator W C u R).subtype).projectionOnto _ _
    (e k : fourRightAnnihilator W C u R)) = k
  rw [Submodule.projectionOnto_apply_left,e.symm_apply_apply]

private theorem block_initial_complement (k : C.ker) :
    complementBlock W C u R (initialColumn W C u R k) = 0 := by
  let e := kernelInsideFourAnnihilator W C u R
  exact Submodule.projectionOnto_apply_right (fourFreeDirections_isCompl W C u R).symm (e k)

private theorem block_free_kernel (k : fourFreeDirections W C u R) :
    kernelBlock W C u R (k : fourRightAnnihilator W C u R) = 0 := by
  change (kernelInsideFourAnnihilator W C u R).symm
    ((C.ker.comap (fourRightAnnihilator W C u R).subtype).projectionOnto _ _
      (k : fourRightAnnihilator W C u R)) = 0
  rw [Submodule.projectionOnto_apply_right]
  rfl

private theorem block_free_complement (k : fourFreeDirections W C u R) :
    complementBlock W C u R (k : fourRightAnnihilator W C u R) = k :=
  Submodule.projectionOnto_apply_left (fourFreeDirections_isCompl W C u R).symm k

/-- All marked rows and the completion are synthesized once in X₀. -/
private def fullDisplacement : FullFourKernelParameter W C u R L a →ₗ[ℝ]
    (C.ker →ₗ[ℝ] fourRightAnnihilator W C u R) where
  toFun t := a.displacement (fun k => ⟨(t.1 k : W),(t.1 k).property.1⟩)
    ((fourFreeDirections W C u R).subtype.comp t.2)
  map_add' d e := by
    ext k
    simp [MarkedKernelCoordinates.displacement,Fintype.linearCombination_apply,smul_add,Finset.sum_add_distrib] <;> abel
  map_smul' c d := by
    apply LinearMap.ext
    intro k
    let X₀ := fourRightAnnihilator W C u R
    let v (j : FourCubicIndex r) : X₀ := ⟨(d.1 j : W),(d.1 j).property.1⟩
    let w : X₀ := (d.2 (a.freePart k) : X₀)
    change Fintype.linearCombination ℝ (fun j => c • v j) (a.read k) + c • w =
      c • (Fintype.linearCombination ℝ v (a.read k) + w)
    rw [smul_add]
    apply congrArg (· + c • w)
    simp only [Fintype.linearCombination_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => smul_comm (a.read k j) c (v j))

private def fullColumns (t : FullFourKernelParameter W C u R L a) :
    C.ker →ₗ[ℝ] fourRightAnnihilator W C u R :=
  initialColumn W C u R + fullDisplacement W C u R L a t

private def readChanges {H : Type*} [AddCommGroup H] [Module ℝ H]
    (π : fourRightAnnihilator W C u R →ₗ[ℝ] H) :
    FullFourKernelParameter W C u R L a →ₗ[ℝ] (C.ker →ₗ[ℝ] H) where
  toFun t := π.comp (fullDisplacement W C u R L a t)
  map_add' t s := by ext k; simp
  map_smul' c t := by ext k; simp

def fullGrassmannDomain : Set (RealRowCoordinates (FullFourKernelParameter W C u R L a)) :=
  grassmannReadDomain ((kernelBlock W C u R).comp (initialColumn W C u R))
    (readChanges W C u R L a (kernelBlock W C u R))

def fullGrassmannImage :
    RealRowCoordinates (FullFourKernelParameter W C u R L a) → RealRowCoordinates (FourGrassmannMap W C u R) :=
  grassmannReadImage ((kernelBlock W C u R).comp (initialColumn W C u R))
    (readChanges W C u R L a (kernelBlock W C u R))
    ((complementBlock W C u R).comp (initialColumn W C u R))
    (readChanges W C u R L a (complementBlock W C u R))

theorem fullGrassmannDomain_open : IsOpen (fullGrassmannDomain W C u R L a) :=
  grassmannReadDomain_open _ _

theorem fullGrassmannImage_smooth :
    ContDiffOn ℝ ∞ (fullGrassmannImage W C u R L a) (fullGrassmannDomain W C u R L a) :=
  grassmannReadImage_smooth _ _ _ _

private theorem fullColumns_in_W (t : FullFourKernelParameter W C u R L a) :
    (fourRightAnnihilator W C u R).subtype.comp (fullColumns W C u R L a t) =
      C.ker.subtype + a.displacement (fun k => (t.1 k : W)) ((fourComplementInclusion W C u R).comp t.2) := by
  apply LinearMap.ext
  intro k
  change (k : W) + ((a.displacement (fun i => ⟨(t.1 i : W),(t.1 i).property.1⟩)
    ((fourFreeDirections W C u R).subtype.comp t.2) k : fourRightAnnihilator W C u R) : W) =
    (k : W) + a.displacement (fun i => (t.1 i : W)) ((fourComplementInclusion W C u R).comp t.2) k
  apply congrArg ((k : W) + ·)
  simp [MarkedKernelCoordinates.displacement,Fintype.linearCombination_apply,fourComplementInclusion]

private theorem recover_projected_columns
    {K H B W : Type*} [AddCommGroup K] [Module ℝ K] [AddCommGroup H] [Module ℝ H]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup W] [Module ℝ W]
    (T : K →ₗ[ℝ] B) (embed : B →ₗ[ℝ] W) (lift : K →ₗ[ℝ] W)
    (left : B →ₗ[ℝ] K) (right : B →ₗ[ℝ] H) (g : K →ₗ[ℝ] H)
    (same : (embed.comp T).range = lift.range)
    (reads : ∀ k j, embed (T k)=lift j → left (T k)=j ∧ right (T k)=g j) :
    Function.Surjective (left.comp T) ∧ ∀ k,right (T k)=g (left (T k)) := by
  constructor
  · intro j
    have mem : lift j∈(embed.comp T).range := same.symm ▸ (show lift j∈lift.range from ⟨j,rfl⟩)
    obtain ⟨k,hk⟩:=mem
    exact ⟨k,(reads k j hk).1⟩
  · intro k
    have mem : embed (T k)∈lift.range := same ▸ (show embed (T k)∈(embed.comp T).range from ⟨k,rfl⟩)
    obtain ⟨j,hj⟩ := mem
    exact (reads k j hj.symm).2.trans (congrArg g (reads k j hj.symm).1.symm)

/-- Equality of the real subspaces, with no chosen basis on the new
plane, suffices for the frame-to-Grassmann map to return that plane. -/
theorem fullGrassmannImage_recovers (g : FourGrassmannMap W C u R)
    (t : FullFourKernelParameter W C u R L a)
    (he : (C.ker.subtype + a.displacement (fun k => (t.1 k : W))
        ((fourComplementInclusion W C u R).comp t.2)).range = (fourGrassmannLift W C u R g).range) :
    realRowCoordinates _ t ∈ fullGrassmannDomain W C u R L a ∧
      fullGrassmannImage W C u R L a (realRowCoordinates _ t) = realRowCoordinates _ g := by
  let X₀ := fourRightAnnihilator W C u R
  let T := fullColumns W C u R L a t
  let π := kernelBlock W C u R
  let σ := complementBlock W C u R
  have hR : (X₀.subtype.comp T).range = (fourGrassmannLift W C u R g).range := by
    rw [fullColumns_in_W]
    exact he
  have hproj {k j : C.ker} (h : (T k : W) = fourGrassmannLift W C u R g j) :
      π (T k) = j ∧ σ (T k) = g j := by
    have h' : T k = initialColumn W C u R j + (g j : X₀) := Subtype.ext h
    rw [h',map_add,map_add,block_initial_kernel,block_free_kernel,block_initial_complement,block_free_complement]
    simp
  have blocks := recover_projected_columns (K := ↥C.ker) (H := ↥(fourFreeDirections W C u R))
    (B := ↥X₀) (W := ↥W) T X₀.subtype (fourGrassmannLift W C u R g) π σ g hR
    (fun _ _ hk => hproj hk)
  have hm (k : C.ker) : ((π.comp (initialColumn W C u R)) + readChanges W C u R L a π t) k = π (T k) :=
    (map_add π _ _).symm
  have hn (k : C.ker) : ((σ.comp (initialColumn W C u R)) + readChanges W C u R L a σ t) k = σ (T k) :=
    (map_add σ _ _).symm
  exact grassmannReadImage_recovers_from_maps (A := FullFourKernelParameter W C u R L a)
    (K := ↥C.ker) (H := ↥(fourFreeDirections W C u R))
    (π.comp (initialColumn W C u R)) (readChanges W C u R L a π)
    (σ.comp (initialColumn W C u R)) (readChanges W C u R L a σ) t g
    (π.comp T) (σ.comp T) hm hn blocks.1 blocks.2

end CommonKernelImage

section FullRowImages

variable {X E J : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [Fintype J] {r : ℕ}
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (u : Fin 4 → X) (R : (i : Fin 4) → Basis (Fin r) ℝ (rightAt W C (u i)))
    (L : (i : Fin 4) → Basis (Fin r) ℝ (leftAt W C (u i)))
    (P : Submodule ℝ X) (pick : Fin 2 ↪ Fin r)
    (a : MarkedKernelCoordinates (fourMarkedLeft W C u L) ℝ)
    (β : J → P) (mask : J → ℝ)

/-- The rank and mixed surjectivity conditions refer to the original
masked columns evaluated on the actual recovered rows. -/
def fourUnfrozenBad (i : Fin 4) (v : Fin r → fourUnfrozenRows W C u R i) : Prop :=
  let b := fun ν => (R i (pick ν) : X)
  let Q := fun j => ((L i j : C.ker) : W) + (v j : W)
  Function.Surjective (mixedCubicScores W P Q b) ∧ span ℝ (range (stressCubicColumn W P β mask b Q)) ≠ ⊤

private def decodeSplitRows {ι U K V H N : Type*}
    [AddCommMonoid U] [Module ℝ U] [AddCommMonoid K] [Module ℝ K]
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid H] [Module ℝ H]
    [AddCommMonoid N] [Module ℝ N]
    (split : U ≃ₗ[ℝ] K × V) (main : (ι → K) ≃ₗ[ℝ] H) (rest : (ι → V) ≃ₗ[ℝ] N) :
    H × N →ₗ[ℝ] (ι → U) :=
  LinearMap.pi fun j =>
    let y := ((LinearMap.proj j).comp main.symm.toLinearMap).comp (LinearMap.fst ℝ H N)
    let z := ((LinearMap.proj j).comp rest.symm.toLinearMap).comp (LinearMap.snd ℝ H N)
    split.symm.toLinearMap.comp (y.prod z)

private theorem decodeSplitRows_encode {ι U K V H N : Type*}
    [AddCommMonoid U] [Module ℝ U] [AddCommMonoid K] [Module ℝ K]
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid H] [Module ℝ H]
    [AddCommMonoid N] [Module ℝ N]
    (split : U ≃ₗ[ℝ] K × V) (main : (ι → K) ≃ₗ[ℝ] H) (rest : (ι → V) ≃ₗ[ℝ] N)
    (v : ι → U) :
    decodeSplitRows split main rest (main (fun j => (split (v j)).1),
      rest (fun j => (split (v j)).2)) = v := by
  funext j
  change split.symm ((main.symm (main _)) j, (rest.symm (rest _)) j) = v j
  rw [main.symm_apply_apply, rest.symm_apply_apply]
  exact split.symm_apply_apply (v j)

private theorem one_unfrozen_bad_charts (i : Fin 4) (p e : ℕ)
    (hgeneral : ∀ T : Finset J, T.card = p → span ℝ (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤) :
    let U := fourUnfrozenRows W C u R i
    let V := fourFrozenRows W C u R P pick i
    let I := RealFrozenPivot W P β mask V r
    ∃ (m : I → ℕ) (O : (k : I) → Set (Fin (m k) → ℝ))
      (f : (k : I) → (Fin (m k) → ℝ) → RealRowCoordinates (Fin r → U)),
      (∀ k, IsOpen (O k) ∧ ContDiffOn ℝ ∞ (f k) (O k) ∧
        m k + finrank ℝ V + 1 = 2*r*r + r*finrank ℝ U) ∧
      ∀ v, fourUnfrozenBad W C u R L P pick β mask i v →
        ∃ k, realRowCoordinates (Fin r → U) v ∈ f k '' O k := by
  classical
  let U := fourUnfrozenRows W C u R i
  let V := fourFrozenRows W C u R P pick i
  let F := fourMixedReadingMap W C u R P pick i
  let S := fourMixedReadingSection W C u R P pick i
  let E := fourUnfreezeEquiv W C u R P pick i
  let H := realRowCoordinates (Fin r → F.range)
  let N := realRowCoordinates (Fin r → V)
  let A := realRowCoordinates (Fin r → U)
  let D : RealRowCoordinates (Fin r → F.range) →ₗ[ℝ] (Fin r → W) :=
    LinearMap.pi fun j => ((U.subtype.comp S).comp (LinearMap.proj j)).comp H.symm.toLinearMap
  let b := fun ν => (R i (pick ν) : X)
  let Q := fun j => ((L i j : C.ker) : W)
  obtain ⟨m,O,f,ho,hf⟩ := real_moving_reading_bad_finite_charts W P β mask
    (fourRightAnnihilator W C u R) (u i) b Q D p e hgeneral hbudget herase
  let decode := decodeSplitRows E H N
  let out := (A.toLinearMap.comp decode).toContinuousLinearMap
  refine ⟨m,O,fun k => out ∘ f k,?_,?_⟩
  · intro k
    have hdim : m k + finrank ℝ V + 1 = finrank ℝ (Fin r → F.range) + 2*r*r + r*finrank ℝ V := (ho k).2.2
    have hbase : finrank ℝ (Fin r → F.range) = r*finrank ℝ F.range := by
      rw [Module.finrank_pi_fintype]
      simp
    have htotal := (fourUnfreeze_dimensions W C u R P pick i).1
    change finrank ℝ U = finrank ℝ F.range + finrank ℝ V at htotal
    refine ⟨(ho k).1,out.contDiff.comp_contDiffOn (ho k).2.1,?_⟩
    change m k + finrank ℝ V + 1 = 2*r*r + r*finrank ℝ U
    rw [hbase] at hdim
    rw [htotal,Nat.mul_add]
    omega
  · intro v hb
    let y := fun j => (E (v j)).1
    let z := fun j => (E (v j)).2
    let s := H y
    have hy (j) : (D s) j = (S (y j) : W) := by
      change (S (H.symm (H y) j) : W) = _
      rw [H.symm_apply_apply]
    have href (j) : (S (y j) : W) + (z j : W) = (v j : W) :=
      congrArg U.subtype (E.symm_apply_apply (v j))
    have hq : (fun j => (Q+D s) j + (z j : W)) = fun j => Q j + (v j : W) := by
      funext j
      change (Q j + D s j) + (z j : W) = _
      rw [hy,add_assoc,href]
    have hmix : mixedCubicScores W P (Q+D s) b = mixedCubicScores W P (fun j => Q j+(v j : W)) b := by
      rw [← hq]
      apply LinearMap.ext
      intro t
      funext j
      change (((Q+D s) j.2 : W) : LinearMap.BilinForm ℝ X) t (b j.1) =
        (((Q+D s) j.2 : W) : LinearMap.BilinForm ℝ X) t (b j.1) +
        ((z j.2 : W) : LinearMap.BilinForm ℝ X) t (b j.1)
      rw [frozenCubicRows_mixed W P _ _ _ (z j.2) t j.1,add_zero]
    obtain ⟨j,t,ht,he⟩ := hf s z (hmix.symm ▸ hb.1) (hq.symm ▸ hb.2)
    refine ⟨j,t,ht,?_⟩
    change out (f j t) = A v
    have pair : out (s, N z) = A v := congrArg A (decodeSplitRows_encode E H N v)
    exact (congrArg out he).trans pair

private theorem compose_open_image_family
    {Choices Param Plane X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (encode:Param→X) (coord:Plane→Y) (bad:Param→Prop) (rep:Plane→Param→Prop)
    (cost:ℕ→Prop) (domain:Set X) (read:X→Y) (opened:IsOpen domain)
    (smooth:ContDiffOn ℝ ∞ read domain)
    (recover:∀ g t,rep g t → encode t∈domain ∧ read (encode t)=coord g)
    (cover:∃(m:Choices→ℕ) (O:(i:Choices)→Set (Fin (m i)→ℝ))
      (f:(i:Choices)→(Fin (m i)→ℝ)→X),
      (∀i,IsOpen (O i) ∧ ContDiffOn ℝ ∞ (f i) (O i) ∧ cost (m i)) ∧
      ∀t,bad t→∃i,encode t∈f i '' O i) :
    ∃(m:Choices→ℕ) (O:(i:Choices)→Set (Fin (m i)→ℝ))
      (f:(i:Choices)→(Fin (m i)→ℝ)→Y),
      (∀i,IsOpen (O i) ∧ ContDiffOn ℝ ∞ (f i) (O i) ∧ cost (m i)) ∧
      ∀ g t, bad t → rep g t → ∃ i, coord g ∈ f i '' O i := by
  obtain ⟨m,O,f,hO,covered⟩:=cover
  refine ⟨m,fun i=>O i∩f i ⁻¹' domain,fun i=>read ∘ f i,?_,?_⟩
  · intro i
    exact ⟨(hO i).2.1.continuousOn.isOpen_inter_preimage (hO i).1 opened,
      smooth.comp ((hO i).2.1.mono inter_subset_left) (fun _ hz=>hz.2),(hO i).2.2⟩
  · intro g t hb hr
    obtain ⟨i,z,hz,he⟩:=covered t hb
    obtain ⟨hd,eq⟩:=recover g t hr
    have mem : f i z ∈ domain := by rw [he]; exact hd
    exact ⟨i,z,⟨hz,mem⟩,(congrArg read he).trans eq⟩

/-- Joint smooth images after unfreezing all the actual mixed readings
and forgetting the left frames. Every point in the domain which gives
the indicated original graph maps back to its Grassmann coordinate. -/
theorem four_full_bad_grassmann_images (p e : ℕ)
    (hgeneral : ∀ T : Finset J, T.card = p → span ℝ (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤) :
    let I := FourRealCubicPivots W C u R P pick β mask
    let Θ := FullFourKernelParameter W C u R L a
    ∃ (m : I → ℕ) (O : (k : I) → Set (Fin (m k) → ℝ))
      (f : (k : I) → (Fin (m k) → ℝ) → RealRowCoordinates (FourGrassmannMap W C u R)),
      (∀ k, IsOpen (O k) ∧ ContDiffOn ℝ ∞ (f k) (O k) ∧
        m k + (∑ i, finrank ℝ (fourFrozenRows W C u R P pick i)) + 4 =
          4*(2*r*r) + finrank ℝ Θ) ∧
      ∀ (g : FourGrassmannMap W C u R) (t : Θ),
        (∀ i, fourUnfrozenBad W C u R L P pick β mask i (fun j => t.1 (i,j))) →
        (C.ker.subtype + a.displacement (fun k => (t.1 k : W))
          ((fourComplementInclusion W C u R).comp t.2)).range = (fourGrassmannLift W C u R g).range →
        ∃ k, realRowCoordinates _ g ∈ f k '' O k := by
  classical
  let V (i : Fin 4) : Type _ := ↥(fourUnfrozenRows W C u R i)
  let G := a.read.ker →ₗ[ℝ] fourFreeDirections W C u R
  let I (i : Fin 4) := RealFrozenPivot W P β mask (fourFrozenRows W C u R P pick i) r
  let A := fourUnfrozenBad W C u R L P pick β mask
  let Θ := FullFourKernelParameter W C u R L a
  let flag (t:Θ) := ∀ i,A i (fun j=>t.1 (i,j))
  let graph (g:FourGrassmannMap W C u R) (t:Θ) :=
    (C.ker.subtype + a.displacement (fun k => (t.1 k : W))
      ((fourComplementInclusion W C u R).comp t.2)).range=(fourGrassmannLift W C u R g).range
  let cost (d:ℕ) := d + (∑ i,finrank ℝ (fourFrozenRows W C u R P pick i)) + 4 =
    4*(2*r*r) + finrank ℝ Θ
  apply compose_open_image_family (Choices := (i:Fin 4)→I i) (realRowCoordinates Θ)
    (realRowCoordinates (FourGrassmannMap W C u R)) flag graph cost
    (fullGrassmannDomain W C u R L a) (fullGrassmannImage W C u R L a)
    (fullGrassmannDomain_open W C u R L a) (fullGrassmannImage_smooth W C u R L a)
    (fullGrassmannImage_recovers W C u R L a)
  have each (i:Fin 4) :
      ∃(m:I i→ℕ) (O:(k:I i)→Set (Fin (m k)→ℝ))
        (f:(k:I i)→(Fin (m k)→ℝ)→RealRowCoordinates (Fin r→V i)),
        (∀k,IsOpen (O k) ∧ ContDiffOn ℝ ∞ (f k) (O k) ∧
          m k + finrank ℝ (fourFrozenRows W C u R P pick i) + 1 = 2*r*r + r*finrank ℝ (V i)) ∧
        ∀v,A i v → ∃k,realRowCoordinates (Fin r→V i) v ∈ f k '' O k :=
    one_unfrozen_bad_charts W C u R L P pick β mask i p e hgeneral hbudget herase
  choose n U f hU hf using each
  exact four_real_row_images_with_cost (V := V) (G := G)
    (fun i=>finrank ℝ (fourFrozenRows W C u R P pick i)) I A n U f hU hf

end FullRowImages

section ActualGrassmannFailure

variable {X E J : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [Fintype J] {r : ℕ}
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (u : Fin 4 → X) (R : (i : Fin 4) → Basis (Fin r) ℝ (rightAt W C (u i)))
    (L : (i : Fin 4) → Basis (Fin r) ℝ (leftAt W C (u i)))
    (P : Submodule ℝ X) (pick : Fin 2 ↪ Fin r)
    (a : MarkedKernelCoordinates (fourMarkedLeft W C u L) ℝ)
    (β : J → P) (mask : J → ℝ)

private theorem fourGrassmannLift_injective (g : FourGrassmannMap W C u R) :
    Function.Injective (fourGrassmannLift W C u R g) := by
  intro x y h
  let X₀ := fourRightAnnihilator W C u R
  have he : initialColumn W C u R x + (g x : X₀) = initialColumn W C u R y + (g y : X₀) :=
    Subtype.ext h
  have hπ := congrArg (kernelBlock W C u R) he
  simpa only [map_add,block_initial_kernel,block_free_kernel,add_zero] using hπ

private def fourGraphKernelEquiv (C' : W →ₗ[ℝ] E) (g : FourGrassmannMap W C u R)
    (he : (fourGrassmannLift W C u R g).range = C'.ker) : C.ker ≃ₗ[ℝ] C'.ker :=
  (LinearEquiv.ofInjective (fourGrassmannLift W C u R g) (fourGrassmannLift_injective W C u R g)).trans
    (LinearEquiv.ofEq _ _ he)

private def fourGraphLeftEquiv (C' : W →ₗ[ℝ] E) (g : FourGrassmannMap W C u R)
    (he : (fourGrassmannLift W C u R g).range = C'.ker) (i : Fin 4) :
    fourGrassmannLeft W C u R g i ≃ₗ[ℝ] leftAt W C' (u i) := by
  let e := fourGraphKernelEquiv W C u R C' g he
  have hv (k : C.ker) : ((e k : C'.ker) : W) = fourGrassmannLift W C u R g k := rfl
  let F := W.subtype.flip (u i)
  refine
    { toFun := fun y => ⟨e y,?_⟩
      invFun := fun y => ⟨e.symm y,?_⟩
      left_inv := fun y => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply _)
      map_add' := fun x y => Subtype.ext (map_add e _ _)
      map_smul' := fun c y => Subtype.ext (map_smul e _ _) }
  · exact y.property
  · change F (fourGrassmannLift W C u R g (e.symm y)) = 0
    rw [← hv,e.apply_symm_apply]
    exact y.property

private theorem pencil_kernel_finrank_balance (x : X) :
    finrank ℝ (leftAt W C x) + finrank ℝ X =
      finrank ℝ (rightAt W C x) + finrank ℝ C.ker := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  let F := (kernelForm W C).flip x
  have hr : finrank ℝ F.flip.range = finrank ℝ F.range := by
    change finrank ℝ (F.dualMap.comp (Module.evalEquiv ℝ X).toLinearMap).range = _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      LinearMap.finrank_range_dualMap_eq_finrank_range]
  have hleft := F.finrank_range_add_finrank_ker
  have hright := F.flip.finrank_range_add_finrank_ker
  change finrank ℝ F.ker + finrank ℝ X = finrank ℝ F.flip.ker + finrank ℝ C.ker
  omega

include L in
/-- If the four left nullities retain their original value, the graph preserves
each original right kernel as a subspace of the direction space. -/
theorem fourGrassmann_rightAt_eq_of_left_finrank (C' : W →ₗ[ℝ] E) (g : FourGrassmannMap W C u R)
    (he : (fourGrassmannLift W C u R g).range = C'.ker)
    (hdim : ∀ i, finrank ℝ (leftAt W C' (u i)) = r) :
    ∀ i, rightAt W C' (u i) = rightAt W C (u i) := by
  have hold (i : Fin 4) : finrank ℝ (rightAt W C (u i)) = r := by
    simpa using Module.finrank_eq_card_basis (R i)
  have hleft : finrank ℝ (leftAt W C (u 0)) = r := by
    simpa using Module.finrank_eq_card_basis (L 0)
  have hbase := pencil_kernel_finrank_balance W C (u 0)
  rw [hleft, hold 0] at hbase
  have hker : finrank ℝ C'.ker = finrank ℝ X :=
    (fourGraphKernelEquiv W C u R C' g he).symm.finrank_eq.trans (Nat.add_left_cancel hbase).symm
  intro i
  have hbalance := pencil_kernel_finrank_balance W C' (u i)
  rw [hdim i, hker] at hbalance
  exact (Submodule.eq_of_le_of_finrank_eq (fourGrassmann_rightAt_le W C u R C' g he i)
    ((hold i).trans (Nat.add_right_cancel hbalance))).symm

private theorem actual_reconstructed_rows_bad (C' : W →ₗ[ℝ] E) (g : FourGrassmannMap W C u R)
    (he : (fourGrassmannLift W C u R g).range = C'.ker)
    (hR : ∀ i,rightAt W C' (u i)=rightAt W C (u i))
    (hschur : ∀ i,Function.Surjective (intrinsicTerminalSchur W P C' (u i)))
    (hbad : ∀ i,allPairsCubicFailure W C' (u i) (fun j=>(β j:X)) mask)
    (L' : (i : Fin 4) → Basis (Fin r) ℝ (fourGrassmannLeft W C u R g i))
    (v : (k : FourCubicIndex r) → fourUnfrozenRows W C u R k.1)
    (hL : ∀ k : FourCubicIndex r,fourGrassmannLift W C u R g (L' k.1 k.2 : C.ker) =
      ((L k.1 k.2 : C.ker) : W) + (v k : W)) :
    ∀ i,fourUnfrozenBad W C u R L P pick β mask i (fun j=>v (i,j)) := by
  intro i
  let F := fourGraphLeftEquiv W C u R C' g he i
  let B := (L' i).map F
  let Z := (R i).map (LinearEquiv.ofEq _ _ (hR i).symm)
  let b := fun ν => Z (pick ν)
  let Q := fun j => ((B j : C'.ker) : W)
  have hQ : Q = (fun j => ((L i j : C.ker) : W) + (v (i,j) : W)) := by
    funext j
    exact hL (i,j)
  have hσ := restrictedCubicSchur_onto_of_intrinsic W P C' (u i) B Z (hschur i)
  have hm := mixedCubicScores_surjective W P (ι := Fin r) Q (fun j => (Z j : X)) pick hσ
  have hb := intrinsic_failure_implies_real_stressCubicColumn_bad W C' (u i) P β mask B b (hbad i)
  change span ℝ (range (stressCubicColumn W P β mask (fun ν => (R i (pick ν) : X)) Q)) ≠ ⊤ at hb
  change Function.Surjective (mixedCubicScores W P Q (fun ν => (R i (pick ν) : X))) at hm
  rw [hQ] at hm hb
  exact ⟨hm,hb⟩

private theorem cover_over_open_window {I X A G T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (encode : G → X) (cost : ℕ → Prop)
    (flag : T → Prop) (graph : G → T → Prop) (compatible : A → G → Prop)
    (rights dims mixed bad : A → Prop)
    (cover : ∃ (m : I → ℕ) (O : (i : I) → Set (Fin (m i) → ℝ))
      (f : (i : I) → (Fin (m i) → ℝ) → X),
      (∀ i, IsOpen (O i) ∧ ContDiffOn ℝ ∞ (f i) (O i) ∧ cost (m i)) ∧
      ∀ g t, flag t → graph g t → ∃ i, encode g ∈ f i '' O i)
    (window : ∃ U : Set X, IsOpen U ∧ 0 ∈ U ∧ ∀ c g, compatible c g →
      encode g ∈ U → rights c → dims c → mixed c → bad c → ∃ t, flag t ∧ graph g t) :
    ∃ (U : Set X) (m : I → ℕ) (O : (i : I) → Set (Fin (m i) → ℝ))
      (f : (i : I) → (Fin (m i) → ℝ) → X),
      IsOpen U ∧ 0 ∈ U ∧
      (∀ i, IsOpen (O i) ∧ ContDiffOn ℝ ∞ (f i) (O i) ∧ cost (m i)) ∧
      ∀ c g, compatible c g → encode g ∈ U → rights c → dims c → mixed c → bad c →
        ∃ i, encode g ∈ f i '' O i := by
  obtain ⟨m, O, f, regular, covers⟩ := cover
  obtain ⟨U, opened, origin, represents⟩ := window
  refine ⟨U, m, O, f, opened, origin, regular, ?_⟩
  intro c g hc hg hr hd hs hb
  obtain ⟨t, ht, eq⟩ := represents c g hc hg hr hd hs hb
  exact covers g t ht eq

private def recoveredImageFrames (g : FourGrassmannMap W C u R) : Prop :=
  ∃ (L' : (i : Fin 4) → Basis (Fin r) ℝ (fourGrassmannLeft W C u R g i))
    (v : (k : FourCubicIndex r) → fourUnfrozenRows W C u R k.1),
    (∀ k : FourCubicIndex r, fourGrassmannLift W C u R g (L' k.1 k.2 : C.ker) =
      ((L k.1 k.2 : C.ker) : W) + (v k : W)) ∧
    (C.ker.subtype + a.displacement (fun k => (v k : W))
      ((fourComplementInclusion W C u R).comp (g.comp a.read.ker.subtype))).range =
      (fourGrassmannLift W C u R g).range

private theorem recoveredImageFrame_window :
    ∃ U : Set (RealRowCoordinates (FourGrassmannMap W C u R)), IsOpen U ∧ 0 ∈ U ∧
      ∀ g : FourGrassmannMap W C u R, realRowCoordinates _ g ∈ U →
        (∀ i, finrank ℝ (fourGrassmannLeft W C u R g i) = finrank ℝ (leftAt W C (u i))) →
          recoveredImageFrames W C u R L a g :=
  fourPoint_recover_nearby_grassmann W C u R L a

private def recoveredImageFlag (t : FullFourKernelParameter W C u R L a) : Prop :=
  ∀ i, fourUnfrozenBad W C u R L P pick β mask i (fun j => t.1 (i,j))

private def recoveredImageGraph (g : FourGrassmannMap W C u R)
    (t : FullFourKernelParameter W C u R L a) : Prop :=
  (C.ker.subtype + a.displacement (fun k => (t.1 k : W))
    ((fourComplementInclusion W C u R).comp t.2)).range = (fourGrassmannLift W C u R g).range

private theorem image_flag_of_recovered (C' : W →ₗ[ℝ] E) (g : FourGrassmannMap W C u R)
    (he : (fourGrassmannLift W C u R g).range = C'.ker)
    (hR : ∀ i, rightAt W C' (u i) = rightAt W C (u i))
    (hschur : ∀ i, Function.Surjective (intrinsicTerminalSchur W P C' (u i)))
    (hbad : ∀ i, allPairsCubicFailure W C' (u i) (fun j => (β j : X)) mask)
    (rec : recoveredImageFrames W C u R L a g) :
    ∃ t, recoveredImageFlag W C u R L P pick a β mask t ∧ recoveredImageGraph W C u R L a g t := by
  obtain ⟨L',v,hL,heq⟩ := rec
  refine ⟨(v,g.comp a.read.ker.subtype), ?_, heq⟩
  exact actual_reconstructed_rows_bad W C u R L P pick β mask C' g he hR hschur hbad L' v hL

private def imageWindowProperty (U : Set (RealRowCoordinates (FourGrassmannMap W C u R))) : Prop :=
  ∀ (C' : W →ₗ[ℝ] E) (g : FourGrassmannMap W C u R), (fourGrassmannLift W C u R g).range = C'.ker →
        realRowCoordinates _ g ∈ U → (∀ i, rightAt W C' (u i) = rightAt W C (u i)) →
        (∀ i, finrank ℝ (leftAt W C' (u i)) = r) →
        (∀ i, Function.Surjective (intrinsicTerminalSchur W P C' (u i))) →
        (∀ i, allPairsCubicFailure W C' (u i) (fun j => (β j : X)) mask) →
        ∃ t, recoveredImageFlag W C u R L P pick a β mask t ∧ recoveredImageGraph W C u R L a g t

private theorem imageWindowProperty_of_frames (U : Set (RealRowCoordinates (FourGrassmannMap W C u R)))
    (recover : ∀ g : FourGrassmannMap W C u R, realRowCoordinates _ g ∈ U →
      (∀ i, finrank ℝ (fourGrassmannLeft W C u R g i) = finrank ℝ (leftAt W C (u i))) →
      recoveredImageFrames W C u R L a g) : imageWindowProperty W C u R L P pick a β mask U := by
  intro C' g he hg hR hdim hschur hbad
  apply image_flag_of_recovered W C u R L P pick a β mask C' g he hR hschur hbad
  apply recover g hg
  intro i
  exact (fourGraphLeftEquiv W C u R C' g he i).finrank_eq.trans
    ((hdim i).trans (by simpa using (Module.finrank_eq_card_basis (L i)).symm))

private theorem map_image_open_window {T : Type*} [TopologicalSpace T] [Zero T]
    (P Q : Set T → Prop) (h : ∃ U : Set T, IsOpen U ∧ 0 ∈ U ∧ P U)
    (imp : ∀ U, P U → Q U) : ∃ U : Set T, IsOpen U ∧ 0 ∈ U ∧ Q U := by
  obtain ⟨U,hu,hz,hp⟩ := h
  exact ⟨U,hu,hz,imp U hp⟩

private theorem image_bad_window :
    ∃ U : Set (RealRowCoordinates (FourGrassmannMap W C u R)), IsOpen U ∧ 0 ∈ U ∧
      ∀ (C' : W →ₗ[ℝ] E) (g : FourGrassmannMap W C u R), (fourGrassmannLift W C u R g).range = C'.ker →
        realRowCoordinates _ g ∈ U → (∀ i, rightAt W C' (u i) = rightAt W C (u i)) →
        (∀ i, finrank ℝ (leftAt W C' (u i)) = r) →
        (∀ i, Function.Surjective (intrinsicTerminalSchur W P C' (u i))) →
        (∀ i, allPairsCubicFailure W C' (u i) (fun j => (β j : X)) mask) →
        ∃ t, recoveredImageFlag W C u R L P pick a β mask t ∧ recoveredImageGraph W C u R L a g t :=
  map_image_open_window (fun U => ∀ g : FourGrassmannMap W C u R, realRowCoordinates _ g ∈ U →
    (∀ i, finrank ℝ (fourGrassmannLeft W C u R g i) = finrank ℝ (leftAt W C (u i))) →
      recoveredImageFrames W C u R L a g) (imageWindowProperty W C u R L P pick a β mask)
    (recoveredImageFrame_window W C u R L a) (imageWindowProperty_of_frames W C u R L P pick a β mask)

/-- Every nearby actual bad held kernel, of the indicated constant
corank and with the nominated right spaces, is covered in its own
Grassmann coordinate. The auxiliary row array, mixed parameters,
witnesses and completion map are all produced from that kernel. -/
theorem actual_four_cubic_bad_grassmann_charts (p e : ℕ)
    (hgeneral : ∀ T : Finset J, T.card = p → span ℝ (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤) :
    let I := FourRealCubicPivots W C u R P pick β mask
    let G := FourGrassmannMap W C u R
    ∃ (U : Set (RealRowCoordinates G)) (m : I → ℕ) (O : (k : I) → Set (Fin (m k) → ℝ))
      (f : (k : I) → (Fin (m k) → ℝ) → RealRowCoordinates G),
      IsOpen U ∧ 0 ∈ U ∧
      (∀ k, IsOpen (O k) ∧ ContDiffOn ℝ ∞ (f k) (O k) ∧
        m k + (∑ i, finrank ℝ (fourFrozenRows W C u R P pick i)) + 4 =
          4*(2*r*r) + finrank ℝ (FullFourKernelParameter W C u R L a)) ∧
      ∀ (C' : W →ₗ[ℝ] E) (g : G), (fourGrassmannLift W C u R g).range = C'.ker →
        realRowCoordinates G g ∈ U →
        (∀ i, rightAt W C' (u i) = rightAt W C (u i)) →
        (∀ i, finrank ℝ (leftAt W C' (u i)) = r) →
        (∀ i, Function.Surjective (intrinsicTerminalSchur W P C' (u i))) →
        (∀ i, allPairsCubicFailure W C' (u i) (fun j => (β j : X)) mask) →
        ∃ k, realRowCoordinates G g ∈ f k '' O k := by
  classical
  let Θ := FullFourKernelParameter W C u R L a
  let G := FourGrassmannMap W C u R
  let cost (d : ℕ) := d + (∑ i, finrank ℝ (fourFrozenRows W C u R P pick i)) + 4 =
    4*(2*r*r) + finrank ℝ Θ
  let flag := recoveredImageFlag W C u R L P pick a β mask
  let graph := recoveredImageGraph W C u R L a
  refine cover_over_open_window (I := FourRealCubicPivots W C u R P pick β mask)
    (realRowCoordinates G) cost flag graph
    (fun (C' : W →ₗ[ℝ] E) g => (fourGrassmannLift W C u R g).range = C'.ker)
    (fun C' => ∀ i, rightAt W C' (u i) = rightAt W C (u i))
    (fun C' => ∀ i, finrank ℝ (leftAt W C' (u i)) = r)
    (fun C' => ∀ i, Function.Surjective (intrinsicTerminalSchur W P C' (u i)))
    (fun C' => ∀ i, allPairsCubicFailure W C' (u i) (fun j => (β j : X)) mask)
    (four_full_bad_grassmann_images W C u R L P pick a β mask p e hgeneral hbudget herase)
    (image_bad_window W C u R L P pick a β mask)

private def chartCoverOnWindow {I A G Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (encode : G → Y) (cost : ℕ → Prop) (compatible : A → G → Prop)
    (conditions : A → Prop → Prop) : Prop :=
  ∃ (U : Set Y) (m : I → ℕ) (O : (k : I) → Set (Fin (m k) → ℝ))
    (f : (k : I) → (Fin (m k) → ℝ) → Y), IsOpen U ∧ 0 ∈ U ∧
    (∀ k, IsOpen (O k) ∧ ContDiffOn ℝ ∞ (f k) (O k) ∧ cost (m k)) ∧
    ∀ c g, compatible c g → encode g ∈ U → conditions c (∃ k, encode g ∈ f k '' O k)

/-- Change the hypotheses of a chart cover on an open neighborhood of the center. -/
private theorem chartCoverOnWindow_of_near {I A G Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (encode : G → Y) (cost : ℕ → Prop) (compatible : A → G → Prop)
    (before after : A → Prop → Prop) (V : Set Y) (hV : IsOpen V) (hz : 0 ∈ V)
    (transfer : ∀ c g, compatible c g → encode g ∈ V → ∀ p, before c p → after c p)
    (cover : chartCoverOnWindow (I := I) encode cost compatible before) :
    chartCoverOnWindow (I := I) encode cost compatible after := by
  obtain ⟨U,m,O,f,hU,hzero,hcost,hcover⟩ := cover
  refine ⟨U ∩ V,m,O,f,hU.inter hV,⟨hzero,hz⟩,hcost,?_⟩
  intro c g hc hg
  exact transfer c g hc hg.2 _ (hcover c g hc hg.1)

private theorem chartCoverOnWindow_of_near_property {I A G Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (encode : G → Y) (cost : ℕ → Prop) (compatible : A → G → Prop)
    (before after : A → Prop → Prop) (P : G → Prop)
    (near : ∃ V : Set Y, IsOpen V ∧ 0 ∈ V ∧ ∀ g, encode g ∈ V → P g)
    (transfer : ∀ c g, compatible c g → P g → ∀ p, before c p → after c p)
    (cover : chartCoverOnWindow (I := I) encode cost compatible before) :
    chartCoverOnWindow (I := I) encode cost compatible after := by
  obtain ⟨V,hV,hzero,hP⟩ := near
  exact chartCoverOnWindow_of_near (I := I) encode cost compatible before after V hV hzero
    (fun c g hc hg => transfer c g hc (hP g hg)) cover

/-- The left dimensions of an actual graph kernel determine its four right
spaces, so the same charts cover the bad kernels with these left dimensions. -/
theorem actual_four_cubic_bad_grassmann_charts_of_left_dimensions (p e : ℕ)
    (hgeneral : ∀ T : Finset J, T.card = p → span ℝ (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤) :
    let I := FourRealCubicPivots W C u R P pick β mask
    let G := FourGrassmannMap W C u R
    ∃ (U : Set (RealRowCoordinates G)) (m : I → ℕ) (O : (k : I) → Set (Fin (m k) → ℝ))
      (f : (k : I) → (Fin (m k) → ℝ) → RealRowCoordinates G),
      IsOpen U ∧ 0 ∈ U ∧
      (∀ k, IsOpen (O k) ∧ ContDiffOn ℝ ∞ (f k) (O k) ∧
        m k + (∑ i, finrank ℝ (fourFrozenRows W C u R P pick i)) + 4 =
          4*(2*r*r) + finrank ℝ (FullFourKernelParameter W C u R L a)) ∧
      ∀ (C' : W →ₗ[ℝ] E) (g : G), (fourGrassmannLift W C u R g).range = C'.ker →
        realRowCoordinates G g ∈ U →
        (∀ i, finrank ℝ (leftAt W C' (u i)) = r) →
        (∀ i, Function.Surjective (intrinsicTerminalSchur W P C' (u i))) →
        (∀ i, allPairsCubicFailure W C' (u i) (fun j => (β j : X)) mask) →
        ∃ k, realRowCoordinates G g ∈ f k '' O k := by
  classical
  let G := FourGrassmannMap W C u R
  let cost (d : ℕ) := d + (∑ i, finrank ℝ (fourFrozenRows W C u R P pick i)) + 4 =
    4*(2*r*r) + finrank ℝ (FullFourKernelParameter W C u R L a)
  let compatible := fun (C' : W →ₗ[ℝ] E) (g : G) => (fourGrassmannLift W C u R g).range = C'.ker
  let right := fun (C' : W →ₗ[ℝ] E) => ∀ i, rightAt W C' (u i) = rightAt W C (u i)
  let dims := fun (C' : W →ₗ[ℝ] E) => ∀ i, finrank ℝ (leftAt W C' (u i)) = r
  let mixed := fun (C' : W →ₗ[ℝ] E) => ∀ i, Function.Surjective (intrinsicTerminalSchur W P C' (u i))
  let bad := fun (C' : W →ₗ[ℝ] E) => ∀ i, allPairsCubicFailure W C' (u i) (fun j => (β j : X)) mask
  refine chartCoverOnWindow_of_near (I := FourRealCubicPivots W C u R P pick β mask)
    (realRowCoordinates G) cost compatible (fun c t => right c → dims c → mixed c → bad c → t)
    (fun c t => dims c → mixed c → bad c → t) univ isOpen_univ (mem_univ _) ?_
    (actual_four_cubic_bad_grassmann_charts W C u R L P pick a β mask p e hgeneral hbudget herase)
  intro C' g he _ _ hcover hdim
  exact hcover (fourGrassmann_rightAt_eq_of_left_finrank W C u R L C' g he hdim) hdim

/-- Near the original kernel, the graph determines the four left dimensions
and right spaces used by the bad-kernel charts. -/
theorem actual_four_cubic_bad_grassmann_charts_of_graph (p e : ℕ)
    (hgeneral : ∀ T : Finset J, T.card = p → span ℝ (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤) :
    let I := FourRealCubicPivots W C u R P pick β mask
    let G := FourGrassmannMap W C u R
    ∃ (U : Set (RealRowCoordinates G)) (m : I → ℕ) (O : (k : I) → Set (Fin (m k) → ℝ))
      (f : (k : I) → (Fin (m k) → ℝ) → RealRowCoordinates G),
      IsOpen U ∧ 0 ∈ U ∧
      (∀ k, IsOpen (O k) ∧ ContDiffOn ℝ ∞ (f k) (O k) ∧
        m k + (∑ i, finrank ℝ (fourFrozenRows W C u R P pick i)) + 4 =
          4*(2*r*r) + finrank ℝ (FullFourKernelParameter W C u R L a)) ∧
      ∀ (C' : W →ₗ[ℝ] E) (g : G), (fourGrassmannLift W C u R g).range = C'.ker →
        realRowCoordinates G g ∈ U →
        (∀ i, Function.Surjective (intrinsicTerminalSchur W P C' (u i))) →
        (∀ i, allPairsCubicFailure W C' (u i) (fun j => (β j : X)) mask) →
        ∃ k, realRowCoordinates G g ∈ f k '' O k := by
  classical
  let G := FourGrassmannMap W C u R
  let cost (d : ℕ) := d + (∑ i, finrank ℝ (fourFrozenRows W C u R P pick i)) + 4 =
    4*(2*r*r) + finrank ℝ (FullFourKernelParameter W C u R L a)
  let compatible := fun (C' : W →ₗ[ℝ] E) (g : G) => (fourGrassmannLift W C u R g).range = C'.ker
  let dims := fun (C' : W →ₗ[ℝ] E) => ∀ i, finrank ℝ (leftAt W C' (u i)) = r
  let mixed := fun (C' : W →ₗ[ℝ] E) => ∀ i, Function.Surjective (intrinsicTerminalSchur W P C' (u i))
  let bad := fun (C' : W →ₗ[ℝ] E) => ∀ i, allPairsCubicFailure W C' (u i) (fun j => (β j : X)) mask
  let graphDims (g : G) := ∀ i : Fin 4,
    finrank ℝ (fourGrassmannLeft W C u R g i) = finrank ℝ (leftAt W C (u i))
  refine chartCoverOnWindow_of_near_property (I := FourRealCubicPivots W C u R P pick β mask)
    (realRowCoordinates G) cost compatible (fun c t => dims c → mixed c → bad c → t)
    (fun c t => mixed c → bad c → t) graphDims (fourGrassmann_left_finrank_near W C u R) ?_
    (actual_four_cubic_bad_grassmann_charts_of_left_dimensions W C u R L P pick a β mask
      p e hgeneral hbudget herase)
  intro C' g he hdim _ hcover
  refine hcover ?_
  intro i
  calc
    finrank ℝ (leftAt W C' (u i)) = finrank ℝ (fourGrassmannLeft W C u R g i) :=
      (fourGraphLeftEquiv W C u R C' g he i).finrank_eq.symm
    _ = finrank ℝ (leftAt W C (u i)) := hdim i
    _ = r := by simpa using Module.finrank_eq_card_basis (L i)

end ActualGrassmannFailure

end CriticalEmbedding.SignedPencils.P03

