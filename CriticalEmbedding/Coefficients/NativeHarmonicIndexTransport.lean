import CriticalEmbedding.Coefficients.NativeCriticalHistoryTransport

/-! The physical height graph used by the terminal validity theorem and
the finite-family critical target are related by the inventory index
isometry. The slot estimate applies to the unpermuted graph and its
actual horizontal normal reader. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold GlobalEmbedding.Paper CriticalEmbedding.Reference
  Installation Installation.FiniteInstallationFamily Installation.NativeAccelerationJets
  NativeStress
open scoped ContDiff Classical InnerProductSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "X" => CriticalEmbedding.E n

private theorem cast_graph_function {a b : ℕ} (h : a=b) (F : M → CriticalEmbedding.E a) :
    (h ▸ F : M → CriticalEmbedding.E b)=HistoryCoordinates.blockIndexIsometry h ∘ F := by
  subst b
  rfl

theorem critical_heightGraph_original {pos : 0<n} («D» : NativeInventory IM M n pos) (h₇ : 7≤n)
    (u : M → ReferenceAmbient n) (vertical : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) :
    initialHeightGraph (inventory_target_size «D») s u (HistoryCoordinates.inventoryHeight «D» vertical)=
      criticalGraphCoordinates n h₇ ∘ referenceGraph u vertical s := by
  rw [initialHeightGraph_eq_reference,cast_graph_function,←inventoryGraphCoordinates_index «D» h₇]
  exact funext (HistoryCoordinates.inventoryGraphCoordinates_graph «D» h₇ u vertical s)

/-- Recover the unpermuted chart slot exactly, including the reader on
the reference normal. The critical state uses the same chart, physical
widths and fitted displacement as the unpermuted state. -/
theorem original_slot_budget_iff {d m k N : ℕ} (room : d+(m+1)=N)
    (data : Recipe M m k) (f u : M → CriticalEmbedding.E d) (v : M → CriticalEmbedding.E (m+1)) (δ : ℝ)
    (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E d) u x)) (door : ProjectionDoor (n:=n) f u)
    (weak : Fin k → M → CriticalEmbedding.E d)
    (mem : ∀ i x,data.weight i x≠0 → weak i x∈normalSpace (I:=IM) f x)
    (e : OpenPartialHomeomorph M X) (r : Fin m → Installation.FiniteInstallationFamily.Scale) (slopes : Fin m → ℝ) (p : Installation.FiniteInstallationFamily.Scale) (μp : ℝ)
    (J : ℕ) (O S : Set X) (cost : ℝ)
    (slot : ∀ y : X,normalSpace (I:=IM) f (e.symm y)) :
    let foot := (e.symm : X → M)
    let localData := data.inChart e
    let oldBank := actualGraphColumns data f u v δ hi door weak mem
    let newBank := actualHeightColumns room data f u v δ hi door weak mem
    let oldF := referenceGraph u v δ ∘ foot
    let newF := initialHeightGraph room δ u v ∘ foot
    let st := ordinaryPrefix (n := n) localData (oldBank.inChart e) oldF r slopes m
    let post := pulseStep (n := n) localData (oldBank.inChart e) st p μp
    let actual := realize (n := n) localData (newBank.inChart e) newF r slopes p μp (m+1)
    JetBudget J p O S (actual.read (fun y => actualHeightWeakReader room f u door (foot y) (slot y))) cost ↔
    JetBudget J p O S (post.read (fun y =>
      graphHorizontalReader (m+1) (horizontalPolarReader f u door (foot y)) (slot y))) cost := by
  subst N
  simp only [initialHeightGraph_eq_reference,realize,if_neg (Nat.not_succ_le_self m)] <;> rfl

/-- The normalized pulse used in the price calculation is the one used
in the terminal validity and funded debit on the original graph. -/
theorem heightGraph_incoming_eq {d m k N : ℕ} (room : d+(m+1)=N)
    (data : Recipe M m k) (f u : M → CriticalEmbedding.E d) (v : M → CriticalEmbedding.E (m+1)) (δ : ℝ)
    (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E d) u x)) (door : ProjectionDoor (n:=n) f u)
    (weak : Fin k → M → CriticalEmbedding.E d)
    (mem : ∀ i x,data.weight i x≠0 → weak i x∈normalSpace (I:=IM) f x)
    (r : Fin m → Installation.FiniteInstallationFamily.Scale) (slopes : Fin m → ℝ) (p : Installation.FiniteInstallationFamily.Scale) (μp : ℝ) :
    let F := referenceGraph u v δ
    let F' := initialHeightGraph room δ u v
    let cols := actualGraphColumns data f u v δ hi door weak mem
    let cols' := actualHeightColumns room data f u v δ hi door weak mem
    let st := realize (n:=n) data cols F r slopes p μp m
    let st' := realize (n:=n) data cols' F' r slopes p μp m
    ∀ (h : cols.Valid (n:=n) data F) (c : Carries (n:=n) F st)
      (h' : cols'.Valid (n:=n) data F') (c' : Carries (n:=n) F' st'),
    incomingPulseMark data cols' F' st' h' c' p=incomingPulseMark data cols F st h c p := by
  subst N
  intro F F' cols cols' st st' h c h' c'
  funext x
  apply Subtype.ext
  let t := (p:ℝ)⁻¹ * data.pulsePhase x
  let read := fun g : M → CriticalEmbedding.E (d+(m+1)) =>
    ‖pulseK data cols (realize (n := n) data cols g r slopes p μp m) (x,t)‖
  have hF : F' = F := initialHeightGraph_eq_reference (N := d+(m+1)) rfl δ u v
  exact congrArg read hF

#print axioms critical_heightGraph_original
#print axioms original_slot_budget_iff
#print axioms heightGraph_incoming_eq
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
