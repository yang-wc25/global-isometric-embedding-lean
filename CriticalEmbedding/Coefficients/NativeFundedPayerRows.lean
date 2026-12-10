import CriticalEmbedding.Coefficients.OriginalPulsePacketElection
import CriticalEmbedding.Coefficients.NativeFundedShapeDomains
import CriticalEmbedding.Endpoint.NativePaymentValidity
import CriticalEmbedding.Endpoint.NativeTerminalGeometry

/-! The supported ordinary payer is the same row of the complete
post-pulse frame, including at boundary points of its charged copies. -/

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Function Set Filter Manifold Matrix Bundle GlobalEmbedding.Paper
open NativeStress Continuation DenseRewrittenFunding DenseFundedCharacters Incidence Incidence.OldRows
  Incidence.OldClassification Incidence.MasterGroup Incidence.FundedGraph Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.SharpBaseline Incidence.PhysicalRegister Incidence.ActualCopies
  Incidence.DetectorElection Installation Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
  Installation.TerminalShapeBudget Installation.FiniteInstallationFamily Convergence Convergence.Smoothing
  Installation.ElectedHarmonics Stress Endpoint
open scoped Classical ContDiff Topology BigOperators InnerProductSpace AtlasParameterInstances

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

section Invoice

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory (IM n) M n pos)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable {Ord : Type*} {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- The fraction is one on the full closed payer support in the
elected chart. This also covers unit strength, when the charged
strength by itself contains no information about the fraction. -/
theorem funded_payer_cutoff_on_support {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (sf : OldLine n → M → ℝ) (d ds σ : Site → M → ℝ)
    (outer : ∀ s, tsupport (d s) ⊆ interior {x | ds s x=1})
    (smooth : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (σ s))
    (layer : ∀ s, tsupport (d s) ⊆ interior {x | σ s x=1} ∧ tsupport (σ s) ⊆ interior {x | ds s x=1})
    (ψ : (g : Group) → SmoothPartitionOfUnity (Fin 2) (IM n) M
      (typeSites (fun s => tsupport (ds s)) upperSiteLabel (fundedReceiver «D».name) g.1))
    (sub : ∀ g, (ψ g).IsSubordinate (goodCopy (fun s => tsupport (ds s)) upperSiteLabel «D».name g))
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (ε : ℝ) (Φ : M → Ax → ℝ)
    (strength : ℝ) (pulseStrength : M → ℝ)
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W)
    (base : SlowDebit.FourPartData Ord (OldLabel n) Ax (PublicMode n) Site (Eu n))
    (e : OpenPartialHomeomorph M (Eu n))
    (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N) (physical : Eu n → Eu N) :
    let inv := (e.symm : Eu n → M)
    let V := restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code)
    let data := nativeSiteMenu «D» (withNativeResidualMasks «D» base sf ds inv) d inv C V
    let F := registeredTerminalFourier «D» T z raw inv
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw inv ε (fun g c x => ψ g c x) data
    ∀ (initial : Window (Register n) (Label data) (Fin «D».beforePulse) (Fin 2) n N N)
      (price : plan.Entry → ℝ) (width : plan.Entry → Installation.TerminalMetricBudget.Scale),
      let v := carriedTerminalWindow F data L id id (fun i => (fun x => Φ x i) ∘ inv)
        (fun i => paidHistoryStrength «D» σ strength pulseStrength i ∘ inv)
        physical {initial with C:=strength,plan:=plan,amplitudePrice:=price,amplitudeWidth:=width}
      MapsTo v.point v.domain e.target →
      ∀ j y, y ∈ v.domain ∩ tsupport (v.b j) →
        donorFraction σ upperSiteLabel j.castSucc (inv (v.point y))=1 := by
  classical
  intro inv V data F plan initial price width v chart j y hy
  let strengthAt (i : Ax) := paidHistoryStrength «D» σ strength pulseStrength i ∘ inv
  have invoice := whole_invoice_inner_fraction «D» z choices raw sf d ds σ outer
    (fun s => (layer s).2) ψ sub C V F base inv L strengthAt ε
  have aff : Continuous v.point := continuous_const.add (continuous_const.smul continuous_id)
  have localInv : ContinuousAt inv (v.point y) :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (chart hy.1))
  let fraction := fun t => donorFraction σ upperSiteLabel j.castSucc (inv (v.point t))
  have cont : ContinuousAt fraction y :=
    (donorFraction_smooth σ smooth upperSiteLabel j.castSucc).continuous.continuousAt.comp
      (localInv.comp aff.continuousAt)
  by_contra neq
  have outside : ({(1:ℝ)}ᶜ : Set ℝ) ∈ 𝓝 (fraction y) :=
    (isClosed_singleton : IsClosed ({1} : Set ℝ)).isOpen_compl.mem_nhds neq
  have nearFraction : {t | fraction t≠1} ∈ 𝓝 y := cont.tendsto outside
  obtain ⟨t,off,paid⟩ := (mem_closure_iff_nhds.mp hy.2) _ nearFraction
  obtain ⟨entry,name,part,amp⟩ := donor_has_invoice v.plan (v.main.amplitude v.receiverSize)
    (fun evt => v.main.carrier evt v.center v.scale) v.point j t paid
  have full := (invoice entry.1 (v.point t) amp).2 entry.2.1 part entry.2.2
  change donorFraction σ upperSiteLabel (v.plan.payName entry).castSucc (inv (v.point t)) = 1 at full
  exact off (by simpa only [name,fraction] using full)

end Invoice

section FrameIdentity

private theorem recipe_window_of_field_eq {Reg Lab Donor Copy : Type*}
    {n d N q : ℕ} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    (w : Window Reg Lab Donor Copy n d N) (map : Eu n → Eu N)
    (f : OldFrame n N q) (payer : Donor → Fin q)
    (old : nativePosition map w.center w.scale = w.old)
    (phase : ∀ j, f.phase (payer j)=w.donorPhase j)
    (weight : ∀ j y, f.modelWeight w.C (payer j) y = w.donorStrength j y)
    (axis : ∀ j y, f.frame y (EuclideanSpace.basisFun (Fin q) ℝ (payer j))=w.donorColumn j y) :
    recipeMaterialWindow w map f payer = w := by
  have ph : (fun j => f.phase (payer j)) = w.donorPhase := funext phase
  have wt : (fun j y => f.modelWeight w.C (payer j) y) = w.donorStrength :=
    funext fun j => funext (weight j)
  have col : (fun j y => f.frame y (EuclideanSpace.basisFun (Fin q) ℝ (payer j))) = w.donorColumn :=
    funext fun j => funext (axis j)
  change {w with old := nativePosition map w.center w.scale, donorPhase := _, donorStrength := _, donorColumn := _} = w
  rw [old,ph,wt,col]

/-- A strength recipe reads the actual final state, even after the target
is reindexed by an isometry. The ordinary axes are read from the original
bank, not chosen separately for each observation. -/
theorem funded_carried_payer_window {n m k N p q d : ℕ} {M Rest Reg Lab Copy : Type*}
    [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
    [Fintype Lab] [Fintype Copy]
    (w : Window Reg Lab (Fin m) Copy n d p) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest))
    (base : Recipe M m k) (χ : Fin m → M → ℝ) (inv : Eu n → M)
    (targetIso : Eu N ≃ₗᵢ[ℝ] Eu p) (F : M → Eu N)
    (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,Eu n)) F x)
    (bank : InitialColumns M N m k) (same : recipeInitialColumns names F seed bank.weak = bank)
    (st : State M N) (carry : Carries (n:=n) F st) (accel : M → Eu N) :
    let data := strengthRecipe base χ w.C
    let physical := fun x => targetIso (st.F (inv x))
    let axes := fun y => targetIso.toLinearIsometry.comp (recipeCarriedAxes F seed st carry (inv (w.point y)))
    let frame := recipeTerminalFrame names data χ inv w.point axes (fun x => targetIso (accel x))
    nativePosition physical w.center w.scale = w.old →
    (∀ j, data.phase j ∘ inv = w.donorPhase j) →
    (∀ j y, data.amplitude j (inv (w.point y)) = w.donorStrength j y) →
    (∀ j y, targetIso (st.read (bank.measured j) (inv (w.point y))) = w.donorColumn j y) →
    recipeMaterialWindow w physical frame (fun j => names.symm (.inl j)) = w := by
  intro data physical axes frame old ph wt row
  have readout := recipeTerminalFrame_ordinary names base χ w.C inv w.point axes (fun x => targetIso (accel x))
  apply recipe_window_of_field_eq w physical frame (fun j => names.symm (.inl j)) old
  · intro j
    exact (readout j 0).2.1.trans (ph j)
  · intro j y
    exact (readout j y).2.2.trans (wt j y)
  · intro j y
    have measured := recipeCarriedAxes_measured names F seed bank.weak st carry j (inv (w.point y))
    rw [same] at measured
    exact (congrArg (fun v : Eu N => targetIso v) measured).trans (row j y)

open Installation.NativeCircleJets Installation.NativeCircleStage
  Installation.DonorGramJets Reference GlobalEmbedding.Paper.SymmetricSquareNorms

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM₀" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM₀) f

variable («D» : NativeInventory (𝓘(ℝ,CriticalEmbedding.E n)) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n → M → ℝ)
  (θ : Fin 2 → M → ℝ) (ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε : ℝ)

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "Rows" => Fin («D».beforePulse+1)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "Target" => CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff (𝓘(ℝ,CriticalEmbedding.E n)) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff (𝓘(ℝ,CriticalEmbedding.E n)) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv (𝓘(ℝ,CriticalEmbedding.E n)) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "mem₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "bound₄" => (fun i x => And.right ((And.left (And.right fields)) i x))
local notation "unit₄" => And.left (And.right (And.right (And.right (And.right fields))))

local notation "data₁" => innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄
local notation "refMap" => graphRegisteredResidual data₁ f u height h₀ hu hh hi door weak mem₄

variable (radii : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : Installation.FiniteInstallationFamily.Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse, ProjectionDoor (n := n)
    ((realize (n := n)
      (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight)
      (actualGraphColumns
        (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) f u height h₀ hi door weak
        ((fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)))
      (Reference.referenceGraph u height h₀) radii slopes rp up) j).F
    ((realize (n := n)
      (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight)
      (actualGraphColumns
        (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) f u height h₀ hi door weak
        ((fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)))
      (Reference.referenceGraph u height h₀) radii slopes rp up) (j+1)).F)
local notation "endState" => states («D».beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "prior" => states «D».beforePulse
local notation "splitAt" => realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄ radii slopes rp up gap
local notation "fraction" => (fun i : Fin «D».beforePulse => donorFraction σ target₀ (Fin.castSucc i))

variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ (Fin ((2*n-1)-n))))
  (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := (𝓘(ℝ,CriticalEmbedding.E n))) (Reference.referenceGraph u height h₀) x)
  (basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] (normalSpace (I := (𝓘(ℝ,CriticalEmbedding.E n))) f) x)
  (same : recipeInitialColumns names (Reference.referenceGraph u height h₀) S
    (Installation.FiniteInstallationFamily.InitialColumns.weak
      (actualGraphColumns
        (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) f u height h₀ hi door weak
        ((fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)))) =
      (actualGraphColumns
        (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) f u height h₀ hi door weak
        ((fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x))))
  (horizontal : ∀ x (j : (Fin ((2*n-1)-n))), (S x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j))))).val =
    ((graphRegisteredResidual (innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight) f u height h₀ hu hh hi door weak
      ((fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x))) x
      (basis x ((EuclideanSpace.basisFun (Fin ((2*n-1)-n)) ℝ) j))).val)
local notation "carried" => recipeCarriedAxes graph₀ S endState endCarry
local notation "pulseVector" => (fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*Installation.FiniteInstallationFamily.Recipe.pulsePhase data₁ x))

include same horizontal in
/-- The four fields inserted by the shape recipe are the literal
funded old map, named phase, reciprocal strength and carried axis.
An arbitrary fixed isometric reindexing includes the critical target's
actual block ordering. The native domain and observations may already
have been restricted to a positive chart core. -/
theorem funded_payer_window_is_recipe {p : ℕ} {Ord : Type*}
    (targetIso : Target ≃ₗᵢ[ℝ] Eu p) (inv : Model → M)
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) Model
      (fun x => Nrm (inv x)))
    (H : SlowDebit.FourPartData Ord (OldLabel n) Rows (PublicMode n)
      (RetainedSite n («D».beforePulse+1)) Model)
    (start : Window (Register n) (Label H) (Fin «D».beforePulse) (Fin 2) n p p)
    (V K : Set Model) :
    let L := fun x => targetIso.toLinearIsometry.comp (splitAt (inv x))
    let physical := fun x => targetIso (Installation.FiniteInstallationFamily.State.F endState (inv x))
    let v := withNativeTangentLift (carriedTerminalWindow T H L id id
      (terminalHistoryPhase data₁ inv) (terminalHistoryStrength data₁ graphCols prior rp inv)
      physical {start with C:=strength})
    let w := workingShapeWindow v V K
    let F := recipeTerminalFrame names data₁ fraction inv w.point
      (fun y => targetIso.toLinearIsometry.comp (carried (inv (w.point y))))
      (fun x => targetIso (pulseVector x))
    recipeMaterialWindow w physical F (fun j => names.symm (.inl j)) = w := by
  intro L physical v w F
  apply funded_carried_payer_window w names
    (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
    fraction inv targetIso graph₀ S graphCols same endState endCarry pulseVector rfl
  · intro j
    change (data₁).phase j ∘ inv = terminalHistoryPhase data₁ inv j.castSucc
    simp only [terminalHistoryPhase, Fin.lastCases_castSucc]
  · intro j y
    change (data₁).amplitude j (inv (w.point y)) =
      terminalHistoryStrength data₁ graphCols prior rp inv j.castSucc (w.point y)
    simp only [terminalHistoryStrength, Fin.lastCases_castSucc, Function.comp_apply]
  · intro j y
    let x := inv (w.point y)
    have split := realizedTerminalSplit_registeredWeak data₁ f u height h₀ hu hh hi door weak
      mem₄ bound₄ unit₄ radii slopes rp up gap x
    exact congrArg (fun z : Target => targetIso z) (split.2 (some j)).symm

end FrameIdentity
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths