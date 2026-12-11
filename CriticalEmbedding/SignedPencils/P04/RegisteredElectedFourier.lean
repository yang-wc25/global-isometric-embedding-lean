import CriticalEmbedding.SignedPencils.P04.RegisteredPhysicalPaidMark
import CriticalEmbedding.Coefficients.InstalledFourierSeparation

/-! # The original elected public scalar and its derivative in the carried packet

The native spectrum extends the two disjoint master registers into one
slow torus. The packet uses that same integer array and the original
raw scalar fields on the material chart. Its two primary reads are
therefore the original scalar functions on the chart, with the same
differential at every point.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module Set Bundle Manifold Matrix GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open CriticalEmbedding.Installation.FiniteInstallationFamily CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.SlowDebit
open CriticalEmbedding.Reference CriticalEmbedding.SignedPencils.P03
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {pos : 0<n} {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance (h : ℕ) : Fintype (RetainedPlanePoint h) := Fintype.ofFinite _
private local instance (h : ℕ) (hpos : 0<h) : Fintype (RetainedFlag (RetainedPlanePoint h) (oldRetainedLines h hpos)) :=
  Fintype.ofFinite _

private theorem extended_register_read {J P : Type*} [Fintype J] [Fintype P]
    (e : J ↪ P) (a : J → ℤ) (v : P → ℝ) :
    dotProduct (fun p => ((extendRegister e a p : ℤ) : ℝ)) v = ∑ j, (a j : ℝ) * v (e j) := by
  classical
  let t := Finset.univ.image e
  let f := fun p => ((extendRegister e a p : ℤ) : ℝ) * v p
  change ∑ p, f p = _
  calc
    _ = ∑ p ∈ t, f p := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hn
      have h : ¬∃ i, e i=p := fun ⟨i,hi⟩ => hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
      simp [f,extendRegister,Function.partialInv,h]
    _ = _ := by
      dsimp only [t]
      rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
      simp only [f,extendRegister_apply]

variable («D» : NativeInventory I M n pos) (raw : «D».Inputs → M → ℝ)
  {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin) {Fib : Eu n → Type*}
  (source : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) Fib)
  (foot : Eu n → M)

/-- Restore D's own rows at the same native source. Reindex its sigma
mode by the pair used in the carried packet. Its two velocity slots
and the material normal fibers are retained verbatim. -/
def registeredElectedFourier :
    TerminalFourierData (Register n) (OldLabel n) (Fin 2 × Fin (count n)) (Eu n) Fib :=
  let initial := {source with slow := fun x => masterSlowMap (fundedTorusAxis n) raw (foot x)}
  let paid := withElectedRows initial Sigma.fst (@firstPublic n) (@secondPublic n) register z.oldRows z.elementary
  {slow := paid.slow
   primaryU := fun l => paid.primaryU ⟨l.1,l.2⟩
   primaryV := fun l => paid.primaryV ⟨l.1,l.2⟩
   residualRow := paid.residualRow
   cosAccel := paid.cosAccel
   sinAccel := paid.sinAccel}

/-- The actual equality is an equality of functions on the whole chart.
Only values in the appropriate master block survive its zero extension. -/
theorem registered_elected_primary_scalar (a : Fin 2) (l : Fin (count n)) (h : Fin 2) :
    let F := registeredElectedFourier «D» raw z source foot
    F.read (F.masterRow ((a,l),h.castSucc)) = publicScalar (fundedTorusAxis n) z raw a l h ∘ foot := by
  intro F
  funext x
  let v := masterSlowMap (fundedTorusAxis n) raw (foot x)
  let c := fun j : MasterRegister n => z.elementary a (.inr (l,h),j)
  have read : F.read (F.masterRow ((a,l),h.castSucc)) x =
      dotProduct (fun i => ((extendRegister (register a) c i : ℤ) : ℝ)) v := by
    fin_cases h <;> rfl
  rw [read,extended_register_read]
  change (∑ j, _ * v (register a j)) = publicScalar (fundedTorusAxis n) z raw a l h (foot x)
  rw [publicScalar_eq]
  apply Finset.sum_congr rfl
  intro j _
  have label : v (register a j) = raw (.inl (basicInput n (Fin «D».ordinaryCount) (RemainingRegister n) a j)) (foot x) := by
    rw [← fundedTorusAxis_public n a j]
    fin_cases a <;> simp [v,masterSlowMap,basicInput]
  rw [label]

/-- Differentiating the actual scalar in an arbitrary material chart
uses the tangent map of that chart into the very same material fiber. -/
theorem registered_elected_primary_first (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (a : Fin 2) (l : Fin (count n)) (h : Fin 2) (x : Eu n)
    (hx : MDifferentiableAt 𝓘(ℝ,Eu n) I foot x) :
    let F := registeredElectedFourier «D» raw z source foot
    let g := F.read (F.masterRow ((a,l),h.castSucc))
    let pub := publicScalar (fundedTorusAxis n) z raw a l h
    DifferentiableAt ℝ g x ∧ ∀ U : Eu n, fderiv ℝ g x U =
      mvfderiv I pub (foot x) (mfderiv 𝓘(ℝ,Eu n) I foot x ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm U)) := by
  intro F g pub
  have read : g = pub ∘ foot := registered_elected_primary_scalar «D» raw z source foot a l h
  have hs : MDifferentiableAt I 𝓘(ℝ,ℝ) pub (foot x) :=
    (linearMaterialPotential_smooth _ _ (fun _ => hr _) : ContMDiff I 𝓘(ℝ,ℝ) ∞ pub).mdifferentiableAt (by simp)
  rw [read]
  refine ⟨(hs.comp x hx).differentiableAt,?_⟩
  intro U
  have chain : mvfderiv 𝓘(ℝ,Eu n) (pub ∘ foot) x =
      (mvfderiv I pub (foot x)).comp (mfderiv 𝓘(ℝ,Eu n) I foot x) := by
    unfold mvfderiv
    rw [mfderiv_comp x hs hx]
    rfl
  rw [mvfderiv_eq_fderiv] at chain
  have val := DFunLike.congr_fun chain ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm U)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using val

/-- Both public angles agree with this actual packet at the same
terminal radius and at the marked amplitude of the carried pulse. -/
theorem registered_elected_primary_angle (a : Fin 2) (l : Fin (count n)) (h : Fin 2)
    (x : Eu n) (s : ℝ) {lo hi : ℝ} (pulse : Icc lo hi) :
    let F := registeredElectedFourier «D» raw z source foot
    ((F.read (F.masterRow ((a,l),h.castSucc)) x/s : ℝ) : Real.Angle) =
      publicAngle (fundedTorusAxis n) z.elementary a l h (registeredPhysicalPaidMark «D» raw (foot x) s pulse).2.1 := by
  intro F
  rw [registered_elected_primary_scalar «D» raw z source foot a l h]
  exact registered_physical_mark_angle «D» raw z (foot x) s pulse a l h

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_elected_primary_first
#print axioms CriticalEmbedding.SignedPencils.P04.registered_elected_primary_angle
