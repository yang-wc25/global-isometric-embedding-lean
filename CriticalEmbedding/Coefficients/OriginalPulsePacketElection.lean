import CriticalEmbedding.Coefficients.NativeGoodPathHurewicz
import CriticalEmbedding.Coefficients.NativeGenuinePathSection
import CriticalEmbedding.Reference.C1Realization
import CriticalEmbedding.Coefficients.NativeCubicFrameCover
import CriticalEmbedding.Coefficients.NativeTerminalElection
import CriticalEmbedding.Reference.CriticalSeed
import CriticalEmbedding.Coefficients.OriginalPulseMarkedPacket
import CriticalEmbedding.Coefficients.NativeTerminalWindow

/-! # Original held readings of the same elected physical packet

The gain of an ordinary reader cancels its old donor amplitude. Every
nonzero master correction is supported where that reader has gain one.
Both statements concern the original labelled rows on the same paid
site layout. The final pulse uses the measured incoming acceleration.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.NativeStress

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance originalPulsePacketElectionCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos «D».name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
local notation "angles₀" s:max x:max => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x

def paidSlotGain (strength : ℝ) (i : Fin («D».beforePulse+1)) (x : M) : ℝ :=
  if i=Fin.last «D».beforePulse then 1 else physicalLeftMultiplier ds target₀ strength i x

include seed in
/-- The finite site support pays the physical multiplier for the entire
signed master column. This identity holds on every original stress,
including points outside the site supports and the final pulse index. -/
theorem paidSlotGain_master {lo hi : ℝ} (strength : ℝ)
    (unit : ∀ site, ∀ x ∈ tsupport (d site), physicalDonorWeight ds target₀ strength (target₀ site) x = 1)
    (s : FiniteInstallationFamily.Scale) (x : M) (pulse : M → Icc lo hi) (a : NormalCoefficientParameters n)
    (i : Fin («D».beforePulse+1)) (Q : Old x) :
    let mark : PaidMark n M lo hi := (x,angles₀ s x,pulse x)
    let L := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let solved (u : M) := solvedScalarFamily layout₀ ds base₀ ε u i
    let diag := pulseDiagonal (Fin.last «D».beforePulse) (pulse x).val i *
      originalSquare (I := IM) x (mvfderiv IM solved x) Q
    paidSlotGain «D» ds strength i x * (L Q i-diag) = L Q i-diag := by
  classical
  intro mark L solved diag
  by_cases hsite : ∃ site, target₀ site=i ∧ d site x≠0
  · obtain ⟨site,ht,hd⟩ := hsite
    have h := unit site x (subset_tsupport _ hd)
    rw [ht] at h
    have hgain : physicalLeftMultiplier ds target₀ strength i x = 1 := by
      change (physicalLeftMultiplier ds target₀ strength i x)⁻¹ = 1 at h
      simpa only [inv_inv,inv_one] using congrArg Inv.inv h
    simp [paidSlotGain,hgain]
  · have h := original_held_packet_columns «D» raw z seed ds pulse a m ρ θ d δ C code ε s x (pulse x) i Q
    let w (e : PublicMode n) := if fundedReceiver «D».name i=e.1 then
      C.mulVec (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code) i) e.2 else 0
    have hz : (∑ site ∈ Finset.univ.filter (fun t => target₀ t=i),
        ∑ e : PublicMode n, ∑ k : Fin 3, d site x * (δ*w e) *
          packetMasterStress «D» raw z seed pulse a s x e k Q) = 0 := by
      apply Finset.sum_eq_zero
      intro site hs
      have hd : d site x=0 := by
        by_contra hn
        exact hsite ⟨site,(Finset.mem_filter.mp hs).2,hn⟩
      simp [hd]
    have hn : L Q i = diag := h.trans (by change diag + _ = diag; rw [hz,add_zero])
    simp [hn]

/-- Reading one coordinate of a packet in mutually orthogonal target
columns. The coefficient on the right is the original measured row,
before any estimates on the finite-scale error. -/
theorem read_packet_slot {J N : ℕ} (v : Fin J → CriticalEmbedding.E N)
    (H R : CriticalEmbedding.E N) (diag G gain : Fin J → ℝ)
    (hn : ∀ i j, inner ℝ (v i) (v j) = if i=j then 1 else 0)
    (hR : ∀ i, inner ℝ (v i) R=0)
    (h : H + ∑ j, diag j • v j = R + ∑ j, G j • v j)
    (hg : ∀ i, gain i * (G i-diag i) = G i-diag i) (i : Fin J) :
    diag i + gain i * inner ℝ (v i) H = G i := by
  classical
  have coeff (f : Fin J → ℝ) : inner ℝ (v i) (∑ j, f j • v j) = f i := by
    rw [inner_sum]
    simp [real_inner_smul_right, hn, mul_ite]
  have z := congrArg (inner ℝ (v i)) h
  simp only [inner_add_right,coeff,hR,zero_add] at z
  have hz : inner ℝ (v i) H = G i-diag i := by linarith
  rw [hz,hg]
  ring

section Graph

variable (strength : ℝ) (weight : Fin 4 → M → ℝ)
local notation "data₀" => originalPulseRecipe «D» raw z m ρ θ ds ε strength weight

variable (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (hw : ∀ i x, weight i x ≠ 0 → weak i x ∈ normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x) (hw₁ : ∀ i x, |weight i x| ≤ 1)
  (hunit : ∀ i x, weight i x ≠ 0 → inner ℝ (weak i x) (weak i x) = 1)
  (radii : Fin «D».beforePulse → FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)

local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₀ f u height h₀ hi door weak hw
local notation "graphValid" => actualGraphColumns_valid data₀ f u height h₀ hu hh hi door weak hw hw₁ hunit
local notation "graphSteps" => realize (n := n) data₀ graphCols graph₀ radii slopes rp up

variable (gap : ∀ j ≤ «D».beforePulse,
  let recipe := originalPulseRecipe «D» raw z m ρ θ ds ε strength weight
  let columns := actualGraphColumns recipe f u height h₀ hi door weak hw
  let history := realize (n := n) recipe columns (Reference.referenceGraph u height h₀) radii slopes rp up
  ProjectionDoor (n := n) (history j).F (history (j+1)).F)

local notation "graphPulse" => incomingPulseMark data₀ graphCols graph₀ (graphSteps «D».beforePulse)
  graphValid (realize_carries data₀ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
local notation "endState" => graphSteps («D».beforePulse+1)
local notation "endCarry" => realize_carries data₀ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "graphWeak" x:max => originalGraphWeakColumn (f := f) «D» u height h₀ hu hh hi door x
local notation "Target" => CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))

private theorem originalAxis_on_graph (i : Fin («D».beforePulse+1)) (x : M) :
    Fin.lastCases (graphCols).spare (graphCols).measured i x =
      graphVerticalReader (actualGraphSlope u height h₀ hi x) ((EuclideanSpace.basisFun (Fin («D».beforePulse+1)) ℝ) i) := by
  rw [graphVerticalReader_basis]
  induction i using Fin.lastCases <;> simp [actualGraphColumns]

set_option maxRecDepth 4096 in
theorem carriedAxis_pairings (x : M) :
    let A (i : Fin («D».beforePulse+1)) := Fin.lastCases (graphCols).spare (graphCols).measured i x
    let Z (i : Fin («D».beforePulse+1)) := (endState).G x (A i)
    let W : Nrm x →ₗᵢ[ℝ] Target :=
      LinearIsometry.comp (σ₁₂ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
        ((endCarry).normalIsometry x) (graphWeak x)
    (∀ i j, inner ℝ (Z i) (Z j) = if i=j then 1 else 0) ∧
      ∀ i y, inner ℝ (Z i) (W y) = 0 := by
  classical
  intro A Z W
  let T := actualGraphSlope u height h₀ hi x
  let J := horizontalPolarReader f u door x
  let basis := EuclideanSpace.basisFun (Fin («D».beforePulse+1)) ℝ
  have hA (i : Fin («D».beforePulse+1)) : A i = graphVerticalReader T (basis i) :=
    originalAxis_on_graph «D» raw z m ρ θ ds ε strength weight u height h₀ hi door weak hw i x
  have mem (i : Fin («D».beforePulse+1)) : A i ∈ normalSpace (I := IM) graph₀ x := by
    refine Fin.lastCases (motive := fun j => A j ∈ normalSpace (I := IM) graph₀ x) ?_ (fun j => ?_) i
    · simpa [A] using (graphValid).spare_mem x
    · simpa [A] using (graphValid).measured_mem j x
  constructor
  · intro i j
    rw [show inner ℝ (Z i) (Z j) = inner ℝ (A i) (A j) from (endCarry).inner_eq x _ _ (mem i) (mem j),
      hA i,hA j,(graphVerticalReader T).inner_map_map]
    exact (orthonormal_iff_ite.mp basis.orthonormal) i j
  · intro i y
    rw [show inner ℝ (Z i) (W y) = inner ℝ (A i) (((graphWeak x) y).val) from
      (endCarry).inner_eq x _ _ (mem i) ((graphWeak x) y).property,hA]
    change inner ℝ (graphVerticalReader T (basis i)) (graphHorizontalReader («D».beforePulse+1) J y) = 0
    let S := graphSplitReader T J
    have ortho := S.inner_map_map (WithLp.toLp 2 (basis i,(0 : Nrm x)))
      (WithLp.toLp 2 ((0 : CriticalEmbedding.E («D».beforePulse+1)),y))
    simpa only [S,graphSplitReader_parts,map_zero,add_zero,zero_add,WithLp.prod_inner_apply,
      inner_zero_right,inner_zero_left] using ortho

set_option maxRecDepth 4096 in
/-- The actual named reader applied to the terminal acceleration, plus
the old pulse or donor diagonal. Both chart directions are arbitrary,
so this equality identifies the measured bilinear form itself. -/
theorem graphPulse_measuredGamma (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (unit : ∀ site, ∀ x ∈ tsupport (d site), physicalDonorWeight ds target₀ strength (target₀ site) x = 1)
    (ordinaryRatio : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
    (a : NormalCoefficientParameters n) (c : M) (center : Model) (s : FiniteInstallationFamily.Scale) (y v w : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) (i : Fin («D».beforePulse+1)) :
    let inv := (extChartAt IM c).symm
    let r := center+(s:ℝ) • y
    let x := inv r
    let hx : x∈(extChartAt IM c).source := (extChartAt IM c).map_target hy
    let tangent := (chart_tangent_equiv hx).choose.symm
    let Q := stressProductProbe x (tangent v) (tangent w)
    let pulse := graphPulse
    let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,angles₀ s x,pulse x)
    let G := nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark
    let T := selectedPacketTable «D» raw z seed inv (pulse ∘ inv) a
    let H := materialChartDebit (originalHistoryDebit «D» raw z m ρ sf θ d ds ε δ C code strength weight
      graphCols graph₀ ordinaryRatio pulseRatio terminalRatio) inv
    let place (b : Model) : Nrm (inv b) →ₗᵢ[ℝ] Target :=
      LinearIsometry.comp (σ₁₂ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
        ((endCarry).normalIsometry (inv b)) (graphWeak (inv b))
    let axis (j : Fin («D».beforePulse+1)) (b : Model) :=
      (endState).read (Fin.lastCases (graphCols).spare (graphCols).measured j) (inv b)
    let p := (data₀).pulseAmplitude x *
      ‖pulseK data₀ graphCols (graphSteps «D».beforePulse) (x,(rp:ℝ)⁻¹*(data₀).pulsePhase x)‖
    let solved (j : Fin («D».beforePulse+1)) (u : M) := solvedScalarFamily layout₀ ds base₀ ε u j
    let diagonal (j : Fin («D».beforePulse+1)) := pulseDiagonal (Fin.last «D».beforePulse) p j *
      originalSquare (I := IM) x (mvfderiv IM (solved j) x) Q
    diagonal i + paidSlotGain «D» ds strength i x *
      inner ℝ (axis i r) (installedAcceleration T H place axis center s y v w) =
        G i (tangent v) (tangent w) := by
  classical
  intro inv r x hx tangent Q pulse mark G T H place axis p solved diag
  let B := fun l => (terminalSpray seed inv (pulse ∘ inv) a l r).toLinearMap
  let R := originalFourierResidual «D» raw z sf ds x B mark.2.1
  have eq := graphPulse_installedAcceleration («D» := «D») (raw := raw) (z := z) (seed := seed)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (strength := strength) (weight := weight) (u := u) (height := height) (h₀ := h₀) (hu := hu) (hh := hh)
    (hi := hi) (door := door) (weak := weak) (hw := hw) (hw₁ := hw₁) (hunit := hunit)
    (radii := radii) (slopes := slopes) (rp := rp) (up := up) (gap := gap)
    (ordinaryRatio := ordinaryRatio) (pulseRatio := pulseRatio) (terminalRatio := terminalRatio) hf a c center s y v w hy
  have pair := carriedAxis_pairings («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (ds := ds)
    (ε := ε) (strength := strength) (weight := weight) (u := u) (height := height) (h₀ := h₀) (hu := hu) (hh := hh)
    (hi := hi) (door := door) (weak := weak) (hw := hw) (hw₁ := hw₁) (hunit := hunit)
    (radii := radii) (slopes := slopes) (rp := rp) (up := up) (gap := gap) x
  apply read_packet_slot (fun j => axis j r) _ (place r (R Q)) diag (fun j => G j (tangent v) (tangent w))
    (fun j => paidSlotGain «D» ds strength j x) pair.1 (fun j => pair.2 j (R Q)) eq _ i
  intro j
  have hg := paidSlotGain_master «D» raw z seed m ρ θ d ds ε δ C code strength unit s x pulse a j Q
  have he := native_original_products «D» raw hf z m ρ θ d ds δ C code ε mark (tangent v) (tangent w) j
  have hrad : p=(pulse x).val := one_mul _
  dsimp only [diag]
  rw [hrad,← he]
  exact hg

end Graph

/-- Fixed reference pulse fields with all five properties used in the
preterminal installation. The rank-three Fourier deformation may vary
later without changing this pulse partition. -/
def ReferencePulseFields (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n) : Prop :=
  (∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight j)) ∧
  (∀ j x, 0 ≤ weight j x ∧ |weight j x| ≤ 1) ∧ (∀ x, ∑ j, weight j x = 1) ∧
  (∀ j x, weak j x ∈ Nrm x) ∧
  (∀ j x, weight j x ≠ 0 → inner ℝ (weak j x) (weak j x) = 1) ∧
  (∀ j, ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ (fun x => weight j x • weak j x))

/-- The elected Fourier mean can now be read at the actual pre-pulse
coordinate, for the very same integer, at every subsequent choice of
preterminal widths. The height graph supplies a valid column family
and the finite installation supplies its consecutive projection doors. -/
def PhysicalPulseMeans (weight : Fin 4 → M → ℝ) (a : NormalCoefficientParameters n) : Prop :=
  ∀ strength : ℝ, 1 ≤ strength →
    let data := originalPulseRecipe «D» raw z m ρ θ ds ε strength weight
    ∀ (N : ℕ) (cols : InitialColumns M N «D».beforePulse 4) (F : M → CriticalEmbedding.E N)
      (radii : Fin «D».beforePulse → FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)
      (valid : cols.Valid (n := n) data F),
      let st := realize (n := n) data cols F radii slopes rp up
      ∀ doors : ∀ j≤«D».beforePulse, ProjectionDoor (n := n) (st j).F (st (j+1)).F,
      let carry := realize_carries data cols F radii slopes rp up valid doors «D».beforePulse
      let pulse := incomingPulseMark data cols F (st «D».beforePulse) valid carry rp
      let T := selectedPacketTable «D» raw z seed (id : M → M) pulse a
      ∀ (ordinaryRatio : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ),
        let H := originalHistoryDebit «D» raw z m ρ sf θ d ds ε δ C code strength weight cols F
          ordinaryRatio pulseRatio terminalRatio
        T.install H = H ∧
        (∀ amp x (v w : TangentSpace IM x), H.family amp x v w = T.meanValue H amp x v w) ∧
        (∀ j x, physicalLeftMultiplier ds target₀ strength j.castSucc x * H.ordinaryWeight j x = 1) ∧
        (∀ site, ∀ x∈tsupport (d site), physicalDonorWeight ds target₀ strength (target₀ site) x = 1) ∧
        ∀ x, H.pulseAmplitude x * ‖pulseK data cols (st «D».beforePulse) (x,(rp:ℝ)⁻¹*H.pulsePhase x)‖ =
          (pulse x).val ∧ H.pulseEnergy x =
            PulseCompanion.energy (2*Real.pi) (fun t => pulseK data cols (st «D».beforePulse) (x,t))

theorem terminalFields_physicalPulseMeans (weight : Fin 4 → M → ℝ) (a : NormalCoefficientParameters n)
    (field : TerminalFieldsAt «D» raw z m ρ sf θ d ds (materialPulseLower 4) (materialPulseUpper 4) δ C code seed a ε) :
    PhysicalPulseMeans «D» raw z seed m ρ sf θ d ds ε δ C code weight a := by
  intro strength hs data N cols F radii slopes rp up valid st doors carry pulse T ordinaryRatio pulseRatio terminalRatio H
  let energy := fun x => PulseCompanion.energy (2*Real.pi) (fun t => pulseK data cols (start F) (x,t))
  obtain ⟨_,unit,_,donor,_,_,_,installed,hmean⟩ :=
    field strength hs pulse ordinaryRatio pulseRatio terminalRatio data.pulseAmplitude energy
  refine ⟨installed,hmean,donor,unit,fun x => ⟨one_mul _,?_⟩⟩
  exact (pulseEnergy_from_initial data cols F (st «D».beforePulse) valid carry x (2*Real.pi)).symm

open RewrittenPrefix Incidence.OldClassification Incidence.BaselineBlocks

variable (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

/-- The same marked original pencil and the same resulting Fourier
mean, after the integer and the positive coupling have both been fixed.
The normal parameter ranges over one ball shared by all locations
and by all forthcoming histories. -/
def ElectedPulseGeometry (weight : Fin 4 → M → ℝ) (rad : ℝ) : Prop :=
  ∃ κ>0, NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g
    (materialPulseLower 4) (materialPulseUpper 4) δ C code ε κ ∧
    (∀ mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4),
      NativeExactHeldAt «D» raw z m ρ θ d ds b g δ C code ε mark ∧
      NativeBasicRankAt «D» raw b mark.1 (nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark) ∧
      PlateauDirections «D».atlas b mark.1 (nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark)) ∧
    (∀ strength : ℝ, 1 ≤ strength → ∀ site, ∀ x∈tsupport (d site),
      physicalDonorWeight ds target₀ strength (target₀ site) x = 1) ∧
    ∀ a ∈ Metric.closedBall (0 : NormalCoefficientParameters n) rad,
      TerminalFieldsAt «D» raw z m ρ sf θ d ds (materialPulseLower 4) (materialPulseUpper 4) δ C code seed a ε ∧
      PhysicalPulseMeans «D» raw z seed m ρ sf θ d ds ε δ C code weight a

/-- Integer selection retains the prescribed cutoff menus, row tests and
code region. The pulse interval was fixed from the four windows alone.
The donor support property and the geometric pencil are bought before
the quotient of the terminal and pulse widths is evaluated. -/
def ElectedPulseFiber (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (Incidence.FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (weight : Fin 4 → M → ℝ) (rad : ℝ) : Prop :=
  let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := IM) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := IM) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := IM) (rewrittenList pos «D».name raw ρ θ base) «D».name (fun j => tsupport (sw j)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms «D».name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows IM (rewrittenList pos «D».name raw ρ θ base) (fundedReceiver «D».name) (Fin.last «D».beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds (materialPulseLower 4) (materialPulseUpper 4) C code z m ∧
          NativeMainlineWindow «D» raw z m ρ sf θ d ds b g (materialPulseLower 4) (materialPulseUpper 4) δ C code ∧
          (let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw
           plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧ RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held) ∧
          ∀ upper : ℝ, 0<upper → ∃ ε ∈ Ioo 0 upper,
            ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad

theorem mainlineFiber_pulsePacket (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (Incidence.FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (weight : Fin 4 → M → ℝ) (rad : ℝ)
    (hrank : ∀ a ∈ Metric.closedBall (0 : NormalCoefficientParameters n) rad, ∀ i x,
      3 ≤ Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (h : NativeMainlineFiber «D» Nmin f₀ t b g old bank w region (materialPulseLower 4) (materialPulseUpper 4) C) :
    ElectedPulseFiber «D» seed C b g Nmin f₀ t old bank w region weight rad := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,detect,choose⟩ := h
  unfold ElectedPulseFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,detect,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hz,cand,paid,hini,hpre⟩ := choose δ hδ J hJ hbase
  refine ⟨z,m,hz,cand,paid,⟨hini,hpre⟩,?_⟩
  intro upper hu
  obtain ⟨ε,hε,κ,hκ,geom,every⟩ := NativeMainlineWindow.choose «D» raw z m ρ sf θ d ds b g
    (materialPulseLower 4) (materialPulseUpper 4) δ C code paid upper hu
  refine ⟨ε,hε,κ,hκ,geom,every,?_,?_⟩
  · intro strength hs
    exact (InstalledRewrittenSites.physical_weights «D».name raw base ρ sf θ sw K O d ds η sites
      (C := strength) (by linarith)).2.1
  · intro a ha
    have field := terminalFieldsAt_of_same_candidate «D» z m ρ sf θ d ds b g
      (materialPulseLower 4) (materialPulseUpper 4) δ C code seed 35 f₀ t sw base K O η sites cand a (hrank a ha) ε
    exact ⟨field,terminalFields_physicalPulseMeans «D» raw z seed m ρ sf θ d ds ε δ C code weight a field⟩

/-- The initial pulse partition and deformation ball are common to
every future positive code region, integer neighborhood, coupling,
ordinary strength and recursive set of physical scales. -/
theorem exists_original_pulse_packet (hn : nativeBasicRankThreshold ≤ n)
    (hf : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (U : M → Set M) (hU : ∀ x, U x ∈ 𝓝 x) (Nmin : Fin 2 → ℕ) :
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n),
      ReferencePulseFields (f := f) weight weak ∧ ∃ rad>0,
      ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
        (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ U c) ∧
        let hd : Module.finrank ℝ Model = n := finrank_euclideanSpace_fin
        let b := (Module.finBasis ℝ Model).reindex (finCongr hd)
        let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
        ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
          (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
        ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
        ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
        ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
        ∃ t : Fin (Module.finrank ℝ (Incidence.FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
          NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
          NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
          ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
            ElectedPulseFiber «D» seed C b g Nmin f₀ t old bank w region weight rad := by
  obtain ⟨weight,weak,mat⟩ := referencePulse_materials seed
  obtain ⟨rad,hr,rank⟩ := seed.rank_neighborhood hf hi
  obtain ⟨hp,«D»,support,C,hC,dist,old,ho,bank,hbank,lib,w,t,rawSeed,basic,region⟩ :=
    exists_original_pulse_mainline (M := M) hn g U hU Nmin
  refine ⟨weight,weak,mat,rad,hr,hp,«D»,support,C,hC,dist,old,ho,bank,hbank,lib,w,t,rawSeed,basic,?_⟩
  intro V hV
  exact mainlineFiber_pulsePacket «D» seed C _ g Nmin _ t old bank w V weight rad rank (region V hV)

#print axioms paidSlotGain_master
#print axioms graphPulse_measuredGamma
#print axioms terminalFields_physicalPulseMeans
#print axioms exists_original_pulse_packet

end CriticalEmbedding.Coefficients.NativeStress
end

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

section Node

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def originalMaterialPivot (i : Fin (finrank ℝ X)) : CubicWitnessPivot X ℝ :=
  { read := (Module.finBasis ℝ X).coord i
    center := Module.finBasis ℝ X i
    normalized := by simp }

theorem originalMaterialPivot_nonzero (x : X) (hx : x≠0) :
    ∃ i : Fin (finrank ℝ X),(originalMaterialPivot i).read x≠0 := by
  by_contra! h
  apply hx
  apply (Module.finBasis ℝ X).repr.injective
  ext i
  exact (h i).trans (by simp)
end Node

#print axioms originalMaterialPivot
#print axioms originalMaterialPivot_nonzero
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

section
open MeasureTheory
open scoped MeasureTheory

private theorem fourSelection_ranges {a b x : ℝ}
    (h : x ∈ Ioc (0:ℝ) (min a b)) :
    x ∈ Ioc (0:ℝ) a ∧ x ∈ Ioc (0:ℝ) b :=
  ⟨⟨h.1,h.2.trans (min_le_left _ _)⟩,h.1,h.2.trans (min_le_right _ _)⟩

private theorem fourSelection_neighborhood {X : Type*} {Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (decode : X ≃L[ℝ] Y) {V : Set X} (opened : IsOpen V) (origin : 0 ∈ V)
    {s : ℝ} (hs : 0 < s) :
    IsOpen (V ∩ decode ⁻¹' Metric.ball (0:Y) s) ∧ (0:X) ∈ V ∩ decode ⁻¹' Metric.ball (0:Y) s := by
  refine ⟨opened.inter (Metric.isOpen_ball.preimage decode.continuous),origin,?_⟩
  simpa only [Set.mem_preimage,map_zero,Metric.mem_ball,dist_self] using hs

end

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) b «D» raw z sf ds seed m ρ θ d δ C ε'


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd (y : UnitSlow)))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)


open Module MeasureTheory CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped MeasureTheory

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "MarkModel" => ModelWithCorners.prod (ModelWithCorners.prod IM (𝓡∂ 1)) 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Patch" e:arg => MaterialKernelPatch «D» raw z m ρ sf θ d ds e δ C code (f := f)
local notation "D₄" => (n-1-96*96)
local notation "Directions" => (Fin 4 → RealRowCoordinates Cov)
local notation "Pivots" => (Fin 4 → Fin (Module.finrank ℝ Cov))
local notation "allPivots" => (fun (e : Pivots) (j : Fin 4) => originalMaterialPivot (X := Cov) (e j))

/-- The retained parameter is a rotation of this particular field. Its
four coordinate pivots run through the full finite menu, including
the independently chosen coordinate on each of the four directions. -/
def OriginalFourRotation (e : ℝ) (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) : Prop :=
  (∀ v : UnitMark,
    (∀ i,seedColumnEnergy ((Ωat B radius ord) (materialRawDecode (n := n) q) v.1 i)=((Rads radius ord) i v.1)^2) ∧
    (∀ i,3≤Module.finrank ℝ ((Ωat B radius ord) (materialRawDecode (n := n) q) v.1 i).toLinearMap.range) ∧
    Surjective (SmallEndpoint.weak «D» raw z m ρ sf θ d ds e δ C code f
      (fun i => columnCoordinates ((Ωat B radius ord) (materialRawDecode (n := n) q) v.1 ((sprayLabel n).symm i))) (sprayMark ord v)) ∧
    NativeCurrentKernelGraph «D» raw z m ρ sf θ d ds e δ C code (f := f) ord radius B (materialRawDecode (n := n) q) v) ∧
  (∀ k : Marks,(∀ i,3≤Module.finrank ℝ
    (materialSpray (f := f) radius B (materialRawDecode (n := n) q) (k.1,k.2.2) i).toLinearMap.range) ∧
    Surjective (materialCompression «D» raw z m ρ sf θ d ds e δ C code (f := f) radius B (materialRawDecode (n := n) q) k)) ∧
  ∃ centers : Finset ((M×Angles)×M),∃ (U : (↥centers) → Set ChartSpace)
    (μ : (↥centers) → ChartSpace → UnitMark) (L : (↥centers) → Type)
    (charts : ∀ j : ↥centers,L j → (Patch e) ord radius B (μ j)),
    (∀ j,IsOpen (U j) ∧ ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞ (μ j) (U j)) ∧
    (∀ k : Marks,∃ j : ↥centers,∃ x∈U j,∃ l : L j,sprayMark ord (μ j x)=k ∧
      (q,x)∈(charts j l).rawSource) ∧
    ∀ (T : Set (Fin 4 → RealChartSpace D₄)) (φ : (Fin 4 → RealChartSpace D₄) → Directions)
      (x : Fin 4 → RealChartSpace D₄),IsOpen T → x∈T → ContDiffAt ℝ ∞ φ x →
      Injective (fderiv ℝ φ x) → ∃ w∈T,∀ j l (p : Pivots),
        (q,φ w)∉(charts j l).ambientFailures b (allPivots p) univ imm

/-- Each nonzero member of a four-tuple is in the active domain of one
of the simultaneous tests used in the actual physical election. -/
theorem original_four_pivots_cover (u : Fin 4 → Cov) (hu : ∀ j,u j≠0) :
    ∃ p : Pivots,∀ j,(allPivots p j).read (u j)≠0 := by
  choose p hp using fun j => originalMaterialPivot_nonzero (u j) (hu j)
  exact ⟨p,hp⟩

#print axioms OriginalFourRotation
#print axioms original_four_pivots_cover
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

section
open MeasureTheory
open scoped MeasureTheory

private theorem fourFiberKeepSites {Flag : Type*} {Switch : Type*} {Patch : Type*}
    {Mask : Type*} {Code : Type*}
    {old : Set Flag} {bank : Set Switch} {region : Set Code}
    {program : Flag → Flag → Prop} {tubes : Switch → Switch → Prop}
    {rows : Flag → Switch → Switch → Prop}
    {sites : Flag → Flag → Switch → Switch → Patch → Patch → Mask → Mask → ℝ → Prop}
    {copies : Patch → Mask → Mask → Prop} {detect : Flag → Switch → Mask → Code → Prop}
    {source target : Flag → Flag → Switch → Switch → Mask → Mask → Code → Prop}
    (given : ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
      program ρ sf ∧ tubes θ sw ∧ rows ρ θ sw ∧
      ∃ K O d ds η, sites ρ sf θ sw K O d ds η ∧ copies K d ds ∧
      ∃ code ∈ region, detect ρ θ d code ∧ source ρ sf θ sw d ds code)
    (extend₀ : ∀ ρ sf θ sw, program ρ sf → ∀ K O d ds η, sites ρ sf θ sw K O d ds η →
      ∀ code, source ρ sf θ sw d ds code → target ρ sf θ sw d ds code) :
    ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
      program ρ sf ∧ tubes θ sw ∧ rows ρ θ sw ∧
      ∃ K O d ds η, sites ρ sf θ sw K O d ds η ∧ copies K d ds ∧
      ∃ code ∈ region, detect ρ θ d code ∧ target ρ sf θ sw d ds code := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,ht,hr,K,O,d,ds,η,hs,hc,code,hcode,hd,pick⟩ := given
  exact ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,ht,hr,K,O,d,ds,η,hs,hc,code,hcode,hd,
    extend₀ ρ sf θ sw prog K O d ds η hs code pick⟩

private theorem fourFiberKeepInteger {Z : Type*} {Choices : Type*}
    {member candidate main₀ mixed directions paid : Z → Choices → Prop}
    (pick : ∃ z m, member z m ∧ candidate z m ∧ main₀ z m ∧ mixed z m ∧ paid z m)
    (rotate : ∀ z m, main₀ z m → directions z m) :
    ∃ z m, member z m ∧ candidate z m ∧ main₀ z m ∧ mixed z m ∧ directions z m ∧ paid z m := by
  obtain ⟨z,m,hz,hc,hm,hx,hp⟩ := pick
  exact ⟨z,m,hz,hc,hm,hx,rotate z m hm,hp⟩

private theorem fourFiberMapRegions {OldSet : Type*} {BankSet : Type*} {Numbers : Type*}
    {Jet : Type*} {Region : Type*} {oldOK : OldSet → Prop} {bankOK library₀ : BankSet → Prop}
    {rewritten : OldSet → BankSet → Numbers → Jet → Prop} {basic₀ : Jet → Prop}
    {positive : Region → Prop} {source target : OldSet → BankSet → Numbers → Jet → Region → Prop}
    (given : ∃ old, oldOK old ∧ ∃ bank, bankOK bank ∧ library₀ bank ∧
      ∃ w t, rewritten old bank w t ∧ basic₀ t ∧
        ∀ region, positive region → source old bank w t region)
    (liftFiber : ∀ old bank w t region, source old bank w t region → target old bank w t region) :
    ∃ old, oldOK old ∧ ∃ bank, bankOK bank ∧ library₀ bank ∧
      ∃ w t, rewritten old bank w t ∧ basic₀ t ∧
        ∀ region, positive region → target old bank w t region := by
  obtain ⟨old,ho,bank,hb,lib,w,t,hs,hr,every⟩ := given
  exact ⟨old,ho,bank,hb,lib,w,t,hs,hr,
    fun region hp => liftFiber old bank w t region (every region hp)⟩

end

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "Slo" => M × Icc lo hi
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε'

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

def OriginalFourDirectionWindow (ord : lo≤hi) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ t : ℝ,0<t ∧ ∀ e∈Ioc 0 t,∃ E : Endp e,
    ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
      (∀ i (y : Slo),0<radius i (y.1,y.2.val)) →
      ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
        ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
        (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
        (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (Equatorial.nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (f := f) (lo := lo) (hi := hi) (code := code)
            «D» raw z m ρ sf θ d ds δ C e y.1 y.2 E.fourier
            (fun i => radius i (y.1,y.2.val))))) ∧
        _root_.CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.NativePhysicalSprayAt
          (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
          «D» raw z m ρ sf θ d ds e δ C ord radius B ∧
        ∀ (extra : Parameter → Prop), (∀ᵐ q : Parameter,extra q) →
          ∀ Vᵣ : Set Parameter,IsOpen Vᵣ → 0∈Vᵣ → ∃ q∈Vᵣ,extra q ∧
            OriginalFourRotation (n := n) (M := M) (pos := pos) (Nmin := Nmin)
              (f := f) (lo := lo) (hi := hi) (code := code) b «D» raw z m ρ sf θ d ds δ C e ord radius B imm q

def NativeFourDirectionFiber (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (ord : lo≤hi) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := IM) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := IM) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := IM) (rewrittenList pos «D».name raw ρ θ base) «D».name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms «D».name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows IM (rewrittenList pos «D».name raw ρ θ base) (fundedReceiver «D».name) (Fin.last «D».beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
            (code := code) «D» 35 f₀ t b g ρ sf θ sw d ds lo hi C z m ∧
          NativeMainlineWindow (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
            (code := code) «D» raw z m ρ sf θ d ds b g lo hi δ C ∧
          TerminalMixedWindow (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
            (code := code) «D» raw z m ρ sf θ d ds b g lo hi δ C seed r ∧
          OriginalFourDirectionWindow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (lo := lo) (hi := hi) (f := f) (code := code) b «D» raw z m ρ sf θ d ds δ C seed ord imm ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held
/-- Both bounds depend only on the dimension. The chart centers,
manifold, metric, parameter neighborhood and Fourier radii do not enter
either estimate. -/
def originalFourThreshold : ℕ := max nativeBasicRankThreshold (6400*(2048+1))

#print axioms OriginalFourDirectionWindow
#print axioms NativeFourDirectionFiber
#print axioms originalFourThreshold
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Bundle Manifold Topology Matrix MeasureTheory GlobalEmbedding.Paper CriticalEmbedding.Phase1
open CriticalEmbedding.Reference Stress Continuation Incidence Incidence.OldRows Incidence.MasterGroup
  Incidence.FundedBaseline Incidence.FundedInventory Incidence.FundedGraph Incidence.PhysicalRegister
  DenseFundedCharacters DenseRewrittenFunding FundedInertia
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff MeasureTheory BigOperators Classical AtlasParameterInstances

-- The two half-reserves give the graph a quarter of the original metric.
private theorem criticalGraphQuarter {metric reserve horizontal vertical total : ℝ}
    (balance : reserve = metric - vertical)
    (half : (1/2:ℝ) * metric ≤ reserve)
    (short : (1/2:ℝ) * reserve ≤ reserve - horizontal)
    (decomp : total = horizontal + vertical) :
    (1/4:ℝ) * metric ≤ metric - total := by
  linarith only [balance, half, short, decomp]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Final" => CriticalEmbedding.E (criticalDim n)
local notation "Vert" => CriticalEmbedding.E Q

def FourDirectionData (f : M → Amb) (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (g : Draft.Metric n M) (U : M → Set M) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (ord : lo≤hi) : Prop :=
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f, ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ U c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
          NativeFourDirectionFiber «D» seed r Nmin f₀ t b g old bank w region lo hi C ord inj

/-- Horizontal coordinates of the same point of the dimension-reindexed
critical target. They take the short graph back to the exact map fed
to the sphere spray. -/
def criticalHorizontalRead (h : 7≤n) : Final →L[ℝ] Amb :=
  (graphHorizontal (2*n-1) Q).comp (criticalGraphCoordinates n h).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem criticalHorizontalRead_graph (h : 7≤n) (f : M → Amb) (b : M → Vert) (δ : ℝ) (x : M) :
    criticalHorizontalRead h (criticalGraphCoordinates n h (referenceGraph f b δ x))=f x := by
  change graphHorizontal (2*n-1) Q ((criticalGraphCoordinates n h).symm
    (criticalGraphCoordinates n h (referenceGraph f b δ x)))=f x
  rw [LinearIsometryEquiv.symm_apply_apply,graphHorizontal_referenceGraph]


attribute [local instance 2000] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm

private theorem criticalGraphWithReserve (h₇ : 7≤n)
    (g : Draft.Metric n M) (horizontal : Draft.horizontalStart n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (u : M → Amb) (b₀ : M → CriticalEmbedding.E (2*n+1))
      (t δ cb db : ℝ) (reserve : Draft.Metric n M),0<t ∧ 0<δ ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ IsEmbedding b₀ ∧
      let f := t • u
      let b := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      let F := criticalGraphCoordinates n h₇ ∘ referenceGraph f b δ
      let d := fun x y : M => (riemannianEDist IM x y).toReal
      ContMDiff IM 𝓘(ℝ,Amb) ∞ f ∧ ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x),
        (∀ x,criticalHorizontalRead h₇ (F x)=f x) ∧
        (∀ x,criticalHeightReadout n h₇ (F x)=δ • b x) ∧
        (∀ x v w,reserve.inner x v w=g.inner x v w-δ^2*inducedMetric (I := IM) b x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤reserve.inner x v v) ∧
        ContMDiff IM 𝓘(ℝ,Final) ∞ F ∧ IsClosedEmbedding F ∧
        (∀ x,Injective (mfderiv IM 𝓘(ℝ,Final) F x)) ∧
        (∀ x v,(1/4:ℝ)*g.inner x v v≤g.inner x v v-inducedMetric (I := IM) F x v v) ∧
        Draft.heightMargins (criticalHeightReadout n h₇ ∘ F) d cb db ∧ Draft.heightMargins F d cb db := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨u,hu,du⟩ := horizontal
  obtain ⟨b₀,h₀,embed,db₀⟩ := heightExists_of_compact (n := n) (M := M)
  let j := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1
  let b := j ∘ b₀
  have hb : ContMDiff IM 𝓘(ℝ,Vert) ∞ b := j.toContinuousLinearMap.contMDiff.comp h₀
  have ib : Injective b := j.injective.comp embed.injective
  obtain ⟨δ,hδ,reserve,exactReserve,half⟩ := exists_reserved_height_metric g b hb
  obtain ⟨t,ht,hf,inj,short⟩ := exists_scaled_short_immersion reserve u hu du
  let f := t • u
  let P := referenceGraph f b δ
  let J := criticalGraphCoordinates n h₇
  let F := J ∘ P
  have sm : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((2*n-1)+Q)) ∞ P := contMDiff_referenceGraph hf hb δ
  have top : IsClosedEmbedding P := isClosedEmbedding_referenceGraph hf hb ib hδ.ne'
  have dP (x : M) : Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E ((2*n-1)+Q)) P x) :=
    injective_mfderiv_referenceGraph (hf.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) (inj x) δ
  have smooth : ContMDiff IM 𝓘(ℝ,Final) ∞ F := J.toLinearIsometry.toContinuousLinearMap.contMDiff.comp sm
  obtain ⟨cb,db,hm⟩ := exists_scaled_vertical_heightMargins h₇ g b₀
    (h₀.of_le (by simp)) embed.injective db₀ hδ
  have readHeight : criticalHeightReadout n h₇ ∘ F = (fun x => j (δ • b₀ x)) := by
    funext x
    exact (criticalHeightReadout_graph h₇ f b δ x).trans (map_smul j δ (b₀ x)).symm
  have heightF : Draft.heightMargins (criticalHeightReadout n h₇ ∘ F)
      (fun x y : M => (riemannianEDist IM x y).toReal) cb db :=
    (congrArg (fun H : M → Vert => Draft.heightMargins H
      (fun x y : M => (riemannianEDist IM x y).toReal) cb db) readHeight).mpr hm
  refine ⟨u,b₀,t,δ,cb,db,reserve,ht,hδ,h₀,embed,hf,inj,criticalHorizontalRead_graph h₇ f b δ,
    ?_,exactReserve,half,smooth,smooth.continuous.isClosedEmbedding (J.injective.comp top.injective),?_,?_,
    heightF,heightMargins_of_linear_projection (F := F) (criticalHeightReadout n h₇)
      (criticalHeightReadout_norm_le n h₇) heightF⟩
  · intro x
    exact criticalHeightReadout_graph h₇ f b δ x
  · intro x
    exact injective_mfderiv_linear_isometry J.toLinearIsometry (sm.mdifferentiableAt (by simp)) (dP x)
  · intro x v
    have transport := inducedMetric_linear_isometry (x := x) J.toLinearIsometry
      (sm.mdifferentiableAt (by simp)) v v
    have decomp := inducedMetric_referenceGraph (x := x) (hf.mdifferentiableAt (by simp))
      (hb.mdifferentiableAt (by simp)) δ v v
    exact criticalGraphQuarter (exactReserve x v v) (half x v) (short x v) (transport.trans decomp)

#print axioms criticalGraphWithReserve
#print axioms FourDirectionData
#print axioms criticalHorizontalRead
#print axioms criticalHorizontalRead_graph
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

-- Pull the normalization back along any surjection onto the pulse interval.
private theorem pulseEnergyAtImage {X Y Z : Type*} {pulse : Y → Z}
    (onto : Surjective pulse) (energy : X × Z → ℝ) (y : X × Z)
    (normalized : ∀ s, energy (y.1,pulse s) = (1:ℝ)^2) :
    energy y = 1 := by
  obtain ⟨s,hs⟩ := onto y.2
  have same : (y.1,pulse s) = y := Prod.ext rfl hs
  exact (congrArg energy same).symm.trans ((normalized s).trans (one_pow 2))

-- Select once inside both closed upper bounds and the requested open bound.
private theorem jointPulseCoupling {P : ℝ → Prop} {s t upper : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < upper)
    (chooseAt : ∀ cap > (0:ℝ), ∃ ε ∈ Ioo 0 cap, P ε) :
    ∃ ε ∈ Ioo 0 upper, ε ∈ Ioc 0 s ∧ ε ∈ Ioc 0 t ∧ P ε := by
  obtain ⟨ε,he,hP⟩ := chooseAt (min upper (min s t)) (lt_min hu (lt_min hs ht))
  have limits := he.2.le.trans (min_le_right upper (min s t))
  exact ⟨ε,⟨he.1,he.2.trans_le (min_le_left _ _)⟩,
    ⟨he.1,limits.trans (min_le_left _ _)⟩,⟨he.1,limits.trans (min_le_right _ _)⟩,hP⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "Label" => Fin (4*n)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:max q:max y:max i:max => materialSpray (n := n) (M := M) (lo := lowerₚ) (hi := upperₚ) (f := f) radius₁ B (materialRawDecode (n := n) q) y i

/-- The material pulse value has the same prescribed primitive energy
after the actual rotation. The identity uses the selected raw vector and
the two original Fourier frequencies. -/
theorem OriginalFourRotation.unit_pair_energy (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {B : M×ℝ → Arr} {q : Parameter}
    (rot : OriginalFourRotation (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z m ρ sf θ d ds δ C ε orderₚ radius₁ B imm q)
    (y : PhysicalSlow) (i : Label) :
    (1/2 : ℝ)*(∑ k : Fin 2, (‖pairCos (accel B q y i) k‖^2+‖pairSin (accel B q y i) k‖^2)/
      (TerminalFourierData.harmonicOrder k : ℝ)^2)=1 := by
  refine (true_pair_energy (accel B q y i)).trans (pulseEnergyAtImage (sprayPulse_onto orderₚ)
    (fun point : PhysicalSlow => seedColumnEnergy (accel B q point i)) y ?_)
  intro s
  let unit : UnitSlow := (y.1,s)
  have pull := materialSpray_pullback (n := n) (M := M) (lo := lowerₚ) (hi := upperₚ) (f := f) orderₚ radius₁ B (materialRawDecode (n := n) q) unit i
  exact (congrArg (fun col : FourEnergy →L[ℝ] Amb => seedColumnEnergy col) pull).trans
    ((rot.1 (unit,0)).1 i)

/-- Every realization of the pulse can read the chosen point of the
closed interval. The linear rows, their coordinate atlas, and the
residual energy use exactly the same rotation. -/
def PhysicalFourDirectionAt (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε,
    ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr), IsOpen V ∧
      (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
      (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (f := f) (lo := lowerₚ) (hi := upperₚ) (code := code) «D» raw z m ρ sf θ d ds δ C ε
          y.1 y.2 E.fourier (fun _ => 1)))) ∧
      NativePhysicalSprayAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds ε δ C orderₚ radius₁ B ∧
      ∀ (extra : Parameter → Prop), (∀ᵐ q : Parameter, extra q) →
        ∀ Vᵣ : Set Parameter, IsOpen Vᵣ → 0∈Vᵣ → ∃ q∈Vᵣ, extra q ∧
          OriginalFourRotation (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z m ρ sf θ d ds δ C ε orderₚ radius₁ B imm q ∧
          ∀ (y : PhysicalSlow) (i : Label),
            (1/2 : ℝ)*(∑ k : Fin 2,(‖pairCos (accel B q y i) k‖^2+
              ‖pairSin (accel B q y i) k‖^2)/(TerminalFourierData.harmonicOrder k : ℝ)^2)=1

theorem elect_joint_pulse_rotations (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (weight : Fin 4 → M → ℝ) (r : ℝ)
    (base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) (sw : Fin 2 → M → ℝ)
    (K O : RetainedSite n («D».beforePulse+1) → Set M) (η : ℝ)
    (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η)
    (main : NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code)
    (mixed : TerminalMixedWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r)
    (rot : OriginalFourDirectionWindow b «D» raw z m ρ sf θ d ds δ C code seed orderₚ imm)
    (upper : ℝ) (hu : 0<upper) :
    ∃ ε∈Ioo 0 upper, ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight r ∧
      PhysicalFourDirectionAt b «D» raw z m ρ sf θ d ds ε δ C code seed imm := by
  obtain ⟨s,hs,good⟩ := rot
  obtain ⟨t,κ₀,ht,_,terminal⟩ := mixed
  obtain ⟨ε,he,es,et,κ,hκ,geom,marks⟩ := jointPulseCoupling hs ht hu
    (NativeMainlineWindow.choose «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code main)
  refine ⟨ε,he,⟨κ,hκ,geom,marks,?_,?_⟩,?_⟩
  · intro strength hs'
    exact (InstalledRewrittenSites.physical_weights «D».name raw base ρ sf θ sw K O d ds η
      sites (C := strength) (zero_lt_one.trans_le hs')).2.1
  · intro a ha
    have field := (terminal ε et).2.1 a ha
    exact ⟨field,terminalFields_physicalPulseMeans «D» raw z seed m ρ sf θ d ds ε δ C code weight a field⟩
  · obtain ⟨E,ready⟩ := good ε es
    obtain ⟨V,B,opened,slab,smooth,norm,compare,spray,rotate⟩ :=
      ready radius₁ (fun _ => contMDiff_const) (fun _ _ => zero_lt_one)
    refine ⟨E,V,B,opened,slab,smooth,norm,compare,spray,?_⟩
    intro extra ae U hU hz
    obtain ⟨q,hq,hx,rotated⟩ := rotate extra ae U hU hz
    exact ⟨q,hq,hx,rotated,OriginalFourRotation.unit_pair_energy b «D» raw z m ρ sf θ d ds ε δ C code imm rotated⟩

def FourDirectionPulseFiber (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (weight : Fin 4 → M → ℝ) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := IM) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := IM) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := IM) (rewrittenList pos «D».name raw ρ θ base) «D».name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms «D».name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows IM (rewrittenList pos «D».name raw ρ θ base) (fundedReceiver «D».name) (Fin.last «D».beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
            (code := code) «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C z m ∧
          NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ∧
          TerminalMixedWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r ∧
          OriginalFourDirectionWindow b «D» raw z m ρ sf θ d ds δ C code seed orderₚ imm ∧
          (∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            PhysicalFourDirectionAt b «D» raw z m ρ sf θ d ds ε δ C code seed imm) ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held

theorem four_direction_pulse_fiber (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (weight : Fin 4 → M → ℝ)
    (full : NativeFourDirectionFiber «D» seed r Nmin f₀ t b g old bank w region lowerₚ upperₚ C orderₚ imm) :
    FourDirectionPulseFiber «D» seed r Nmin f₀ t b g old bank w region C weight imm := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,det,select⟩ := full
  unfold FourDirectionPulseFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,det,?_⟩
  intro δ hδ J openJ mem
  obtain ⟨z,m,inJ,cand,main,mixed,rot,initial,prefixPass⟩ := select δ hδ J openJ mem
  exact ⟨z,m,inJ,cand,main,mixed,rot,elect_joint_pulse_rotations b «D» raw z m ρ sf θ d ds δ C code
    seed g imm weight r base sw K O η sites main mixed rot,initial,prefixPass⟩

/-- The pulse partition and both coefficient families occupy the same
reference normal bundle and use the same raw material parameters. -/
def FourDirectionPulseData (f : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (g : Reference.Draft.Metric n M) (U : M → Set M) (Nmin : Fin 2 → ℕ) : Prop :=
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),ReferencePulseFields (f := f) weight weak ∧
    ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ U c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
          FourDirectionPulseFiber «D» seed r Nmin f₀ t b g old bank w region C weight imm

theorem FourDirectionData.with_pulse {f : M → Amb} {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)}
    {g : Reference.Draft.Metric n M} {U : M → Set M} {Nmin : Fin 2 → ℕ}
    (initialData : FourDirectionData f imm g U Nmin lowerₚ upperₚ orderₚ) :
    FourDirectionPulseData f imm g U Nmin := by
  delta FourDirectionPulseData
  intro hd
  obtain ⟨seed,r,hr,hpos,«D»,support,C,minors,distance,old,ho,bank,hb,lib,w,t,initial,basic,every⟩ :=
    initialData
  obtain ⟨weight,weak,fields⟩ := referencePulse_materials seed
  refine ⟨seed,weight,weak,fields,r,hr,hpos,«D»,support,C,minors,distance,old,ho,bank,hb,lib,w,t,initial,basic,?_⟩
  intro region hreg
  exact four_direction_pulse_fiber (pos := hpos) (f := f)
    (b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)) («D» := «D») (C := C) (seed := seed) (g := g)
    imm r Nmin (fun _ _ => 0) t old bank w region weight (every region hreg)

#print axioms OriginalFourRotation.unit_pair_energy
#print axioms PhysicalFourDirectionAt
#print axioms elect_joint_pulse_rotations
#print axioms FourDirectionPulseFiber
#print axioms four_direction_pulse_fiber
#print axioms FourDirectionPulseData
#print axioms FourDirectionData.with_pulse
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance pathCheckrelClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance pathChecksqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance pathCheckcompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

open CategoryTheory CategoryTheory.Limits ColorCarrier ColorCarrier.RelativeDisks

section NormalColumns
variable {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Apply a fixed linear map to the four physical energy columns. -/
def changeColumns (T : F →L[ℝ] V) : EnergyColumnSpace F →L[ℝ] EnergyColumnSpace V :=
  columnCoordinates.comp (((ContinuousLinearMap.compL ℝ FourEnergy F V) T).comp energyColumnOperator)

theorem changeColumns_operator (T : F →L[ℝ] V) (a : EnergyColumnSpace F) :
    energyColumnOperator (changeColumns T a)=T.comp (energyColumnOperator a) :=
  operator_coordinates _

theorem changeColumns_linear (T : F →L[ℝ] V) (a : EnergyColumnSpace F) :
    energyColumnEquiv.symm (changeColumns T a)=T.toLinearMap.comp (energyColumnEquiv.symm a) :=
  congrArg ContinuousLinearMap.toLinearMap (changeColumns_operator T a)

theorem changeColumns_entry (T : F →L[ℝ] V) (a : EnergyColumnSpace F) (i : Fin 4) :
    changeColumns T a i=T (a i) := by
  have entry := congrArg (fun B : EnergyColumnSpace F => B i) (coordinates_operator a)
  exact congrArg T entry

theorem normal_column_norm (N : Submodule ℝ V) (a : EnergyColumnSpace N) :
    ‖changeColumns N.subtypeL a‖=‖a‖ := by
  have sq : ‖changeColumns N.subtypeL a‖^2=‖a‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    rw [changeColumns_entry]
    rfl
  nlinarith [norm_nonneg (changeColumns N.subtypeL a),norm_nonneg a]

theorem normal_column_rank (N : Submodule ℝ V) (a : EnergyColumnSpace N) :
    Module.finrank ℝ ((energyColumnEquiv (V := V)).symm (changeColumns N.subtypeL a)).range =
      Module.finrank ℝ ((energyColumnEquiv (V := N)).symm a).range := by
  rw [changeColumns_linear,LinearMap.range_comp]
  exact (((energyColumnEquiv (V := N)).symm a).range.equivMapOfInjective N.subtype Subtype.val_injective).finrank_eq.symm

theorem normal_columns_read_back (N : Submodule ℝ V) (a : EnergyColumnSpace N) :
    changeColumns N.orthogonalProjectionOnto (changeColumns N.subtypeL a)=a := by
  apply PiLp.ext
  intro i
  rw [changeColumns_entry,changeColumns_entry]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := N) (a i)

private theorem projected_lift_operator (N : Submodule ℝ V) (a : EnergyColumnSpace N) :
    (N.orthogonalProjectionOnto.comp (energyColumnOperator (changeColumns N.subtypeL a))).toLinearMap =
      (energyColumnEquiv (V := N)).symm a :=
  (congrArg ContinuousLinearMap.toLinearMap
    (changeColumns_operator N.orthogonalProjectionOnto (changeColumns N.subtypeL a)).symm).trans
    (congrArg (energyColumnEquiv (V := N)).symm (normal_columns_read_back N a))

theorem ambient_columns_read_back (N : Submodule ℝ V) (a : EnergyColumnSpace V) :
    changeColumns N.subtypeL (changeColumns N.orthogonalProjectionOnto a)=projectColumns N.starProjection a := by
  change _ = changeColumns N.starProjection a
  apply PiLp.ext
  intro i
  rw [changeColumns_entry,changeColumns_entry,changeColumns_entry]
  rfl
end NormalColumns

/-- Transport relative fillings along explicit inverse continuous coordinate
maps. Membership in the distinguished subspace is preserved in both
directions, including for all intermediate boundary positions. -/
theorem relative_via_coordinates {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (r : C(Y,Z)) (l : C(Z,Y)) (fixed : ∀ y,l (r y)=y) (S : Set Y) (T : Set Z)
    (restrict : ∀ y∈S,r y∈T) (recover : ∀ z∈T,l z∈S)
    (d : ℕ) (fill : RelativeDiskContractions d T) : RelativeDiskContractions d S := by
  intro m fee f side
  obtain ⟨H,start,last,boundary⟩ := fill m fee (r.comp f) (fun s => restrict _ (side s))
  exact ⟨l.comp H,fun v => (congrArg l (start v)).trans (fixed _),fun v => recover _ (last v),
    fun t s => recover _ (boundary t s)⟩

-- Transfer one part of an election without expanding its final assertion.
private theorem passChoice {α : Sort*} {P Q : α → Prop} (h : ∃ a, P a)
    (step : ∀ a, P a → Q a) : ∃ a, Q a :=
  h.elim fun a ha => ⟨a, step a ha⟩

private theorem passChoiceWith {α : Sort*} {A P Q : α → Prop} (h : ∃ a, A a ∧ P a)
    (step : ∀ a, A a → P a → Q a) : ∃ a, A a ∧ Q a :=
  h.elim fun a ha => ⟨a, ha.1, step a ha.1 ha.2⟩

private theorem passFact {A P Q : Prop} (h : A ∧ P) (step : A → P → Q) : A ∧ Q :=
  ⟨h.1, step h.1 h.2⟩

private theorem passFacts {A B P Q : Prop} (h : A ∧ B ∧ P) (step : A → B → P → Q) : A ∧ B ∧ Q :=
  ⟨h.1, h.2.1, step h.1 h.2.1 h.2.2⟩

private theorem relative_homeomorph {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (S : Set Y) (T : Set Z) (zero : ∀ y, e y ∈ T ↔ y ∈ S)
    (d : ℕ) (fill : RelativeDiskContractions d T) : RelativeDiskContractions d S := by
  refine relative_via_coordinates ⟨e,e.continuous⟩ ⟨e.symm,e.symm.continuous⟩
    e.symm_apply_apply S T (fun y hy => (zero y).mpr hy) ?_ d fill
  intro z hz
  apply (zero (e.symm z)).mp
  rwa [e.apply_symm_apply]

private theorem three_positive_windows {P : ℝ → Prop} {a b c : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (build : ∀ t : ℝ,t∈Ioc 0 a → t∈Ioc 0 b → t∈Ioc 0 c → |t|≤c → P t) :
    ∃ η : ℝ,0<η ∧ ∀ t∈Ioc 0 η,P t := by
  refine ⟨min a (min b c),lt_min ha (lt_min hb hc),?_⟩
  intro t ht
  obtain ⟨ta,tbc⟩ := le_min_iff.mp ht.2
  obtain ⟨tb,tc⟩ := le_min_iff.mp tbc
  exact build t ⟨ht.1,ta⟩ ⟨ht.1,tb⟩ ⟨ht.1,tc⟩ ((abs_of_pos ht.1).le.trans tc)

private theorem lift_read_on_image {X Y : Type*} (lift : X → Y) (read : Y → X)
    (back : ∀ x, read (lift x) = x) (x : X) :
    lift (read (lift x)) = lift x :=
  congrArg lift (back x)

private def sectionHomeomorph {A X T : Type*} [TopologicalSpace A]
    [TopologicalSpace X] [TopologicalSpace T] {S : A → Prop}
    (U : X → Prop) {V : Subtype U × T → Prop}
    (read : C(A,X × T)) (lift : C(X × T,A))
    (left : ∀ p : Subtype S, lift (read p.val)=p.val)
    (right : ∀ u, read (lift u)=u)
    (radius : ∀ p : Subtype S,U (read p.val).1)
    (forward : ∀ p : Subtype S,V (⟨(read p.val).1,radius p⟩,(read p.val).2))
    (back : ∀ q : Subtype V,S (lift (q.val.1.val,q.val.2))) :
    Subtype S ≃ₜ Subtype V where
  toFun p := ⟨(⟨(read p.val).1,radius p⟩,(read p.val).2),forward p⟩
  invFun q := ⟨lift (q.val.1.val,q.val.2),back q⟩
  left_inv p := Subtype.ext (left p)
  right_inv q := by
    have inv := right (q.val.1.val,q.val.2)
    have fstEq := congrArg Prod.fst inv
    have sndEq := congrArg Prod.snd inv
    exact Subtype.ext (Prod.ext (Subtype.ext fstEq) sndEq)
  continuous_toFun := by
    have cr : Continuous (fun p : Subtype S => read p.val) := read.continuous.comp continuous_subtype_val
    exact ((cr.fst.subtype_mk _).prodMk cr.snd).subtype_mk _
  continuous_invFun := by
    have cf : Continuous (fun q : Subtype V => (q.val.1.val,q.val.2)) :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)
    exact (lift.continuous.comp cf).subtype_mk _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance pathCheckoldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance pathCheckoldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance pathCheckoldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) b «D» raw z sf ds seed m ρ θ d δ C ε'

variable (e : GlobalPolynomialEndpoint.UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (code := code) (f := f) b «D» raw z sf ds seed m ρ θ d δ C ε)
  («λ₀» : ℝ) (R : OldLine n → M × Icc lo hi → ℝ) (hR : ∀ i y,0<R i y)

local notation "Ept" => materialEndpoint (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ)
  (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
  (lo := lo) (hi := hi) (f := f) (seed := seed) (e := e) («λ₀» := «λ₀») R hR
local notation "Pol" => (e.samples → G →L[ℝ] Amb)
local notation "Vary" => Variables (OldLine n) EC Pol
local notation "Point" => (Slo × Vary) × unitInterval
local notation "Good" => materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) «D» raw z m ρ sf θ d ds ε δ C e.fourier

local notation "TruePath" y:max => {p : C(unitInterval,Arr × Pol) // Endpoint.Genuine (Ept y) (Good y) p}
local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ)

local notation "NF" y:max => EnergyColumnSpace (Nrm (Prod.fst (y : Slo)))
local notation "NP" y:max => (e.samples → Old (Prod.fst (y : Slo)) →L[ℝ] Nrm (Prod.fst y))
local notation "Intr" y:max => ((OldLine n → NF y) × NP y)
local notation "Sect" y:max => Endpoint.goodSpace (Ept y) (Good y)
local notation "IntGood" y:max => prescribedEnergyGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code) (P := NP y) «D» raw z m ρ sf θ d ds δ C ε (Prod.fst (y : Slo)) (Prod.snd y)
  e.fourier (fun i => R i y) (ContinuousLinearMap.id ℝ (NP y))
local notation "Pair" y:max => nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε (Prod.fst (y : Slo)) (Prod.snd y) e.fourier (fun i => R i y)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g e «λ₀» R hR}

private def liftState (y : Slo) : C(Intr y, Arr × Pol) where
  toFun p := (fun i => changeColumns (Nrm y.1).subtypeL (p.1 i),fun j => liftPoly «D» (f := f) y.1 (p.2 j))
  continuous_toFun := (continuous_pi (fun i => (changeColumns (Nrm y.1).subtypeL).continuous.comp
    ((continuous_apply i).comp continuous_fst))).prodMk (continuous_pi (fun j => by
      change Continuous (fun p : Intr y => (Nrm y.1).subtypeL.comp ((p.2 j).comp (ProbeRetraction.original «D» y.1)))
      exact continuous_const.clm_comp (((continuous_apply j).comp continuous_snd).clm_comp continuous_const)))

private def readState (y : Slo) : C(Arr × Pol, Intr y) where
  toFun p := (fun i => changeColumns (Nrm y.1).orthogonalProjectionOnto (p.1 i),fun j => compressPoly «D» (f := f) y.1 (p.2 j))
  continuous_toFun := (continuous_pi (fun i => (changeColumns (Nrm y.1).orthogonalProjectionOnto).continuous.comp
    ((continuous_apply i).comp continuous_fst))).prodMk (continuous_pi (fun j => by
      change Continuous (fun p : Arr × Pol => (Nrm y.1).orthogonalProjectionOnto.comp
        ((p.2 j).comp (originalProbes «D».atlas y.1)))
      exact continuous_const.clm_comp (((continuous_apply j).comp continuous_snd).clm_comp continuous_const)))

local notation "liftY" y:max => liftState («D» := «D») (f := f) (e := e) y
local notation "readY" y:max => readState («D» := «D») (f := f) (e := e) y

private theorem read_lift (y : Slo) (p : Intr y) : (readY y) ((liftY y) p)=p := by
  apply Prod.ext
  · funext i
    exact normal_columns_read_back (Nrm y.1) (p.1 i)
  · funext j
    exact compress_liftPoly «D» (f := f) y.1 (p.2 j)

private theorem lift_read (y : Slo) (p : Sect y) : (liftY y) ((readY y) p.val)=p.val := by
  apply Prod.ext
  · funext i
    exact (ambient_columns_read_back (Nrm y.1) (p.val.1 i)).trans (p.property.1 i).1
  · exact p.property.2.1

private theorem liftedGood_iff (y : Slo) (p : Intr y) :
    (liftY y) p ∈ Good y ↔
      (∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm y.1)).symm (p.1 i)).range) ∧
      ∀ k,Surjective (fullEnergyCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 e.fourier p.1 p.2 k) := by
  have B (i) : ((Nrm y.1).orthogonalProjectionOnto.comp (energyColumnOperator (((liftY y) p).1 i))).toLinearMap =
      (energyColumnEquiv (V := Nrm y.1)).symm (p.1 i) :=
    projected_lift_operator (Nrm y.1) (p.1 i)
  have U : (fun j => compressPoly «D» (f := f) y.1 (((liftY y) p).2 j))=p.2 := funext fun j => compress_liftPoly «D» (f := f) y.1 (p.2 j)
  change ((∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Amb)).symm (changeColumns (Nrm y.1).subtypeL (p.1 i))).range) ∧
    ∀ k,Surjective (indexedOperator (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (f := f)
      (code := code) «D» raw z sf ds m ρ θ d δ C ε e.fourier y.1 y.2
      (fun i => ((Nrm y.1).orthogonalProjectionOnto.comp (energyColumnOperator (((liftY y) p).1 i))).toLinearMap)
      (fun j => compressPoly «D» (f := f) y.1 (((liftY y) p).2 j)) k)) ↔ _
  simp_rw [normal_column_rank,B,U]
  rfl

/-- The two actual good spaces in the same slow fiber are homeomorphic.
The first coordinates preserve the Hilbert norms of all four-column arrays. -/
def materialGoodCoordinates (y : Slo) : Sect y ≃ₜ IntGood y := by
  let r (p : Sect y) := (readY y) p.val
  have radius (p : Sect y) (i) : ‖(r p).1 i‖=R i y := by
    have restore := congrArg (fun z : Arr × Pol => z.1 i) (lift_read (e := e) (R := R) (hR := hR) («λ₀» := «λ₀») y p)
    exact (normal_column_norm (Nrm y.1) ((r p).1 i)).symm.trans ((congrArg norm restore).trans (p.property.1 i).2)
  let forget (q : IntGood y) : Intr y := (q.val.1.val,q.val.2)
  refine sectionHomeomorph (A := Arr × Pol) (X := OldLine n → NF y) (T := NP y)
    (V := IntGood y) (fun z : OldLine n → NF y => ∀ i, ‖z i‖=R i y)
    (readY y) (liftY y) (lift_read (e := e) («λ₀» := «λ₀») (R := R) (hR := hR) y)
    (read_lift (e := e) y) radius ?_ ?_
  · intro p
    exact (liftedGood_iff (e := e) y (r p)).mp ((lift_read (e := e) («λ₀» := «λ₀») (R := R) (hR := hR) y p).symm ▸ p.property.2.2)
  · intro q
    let u := forget q
    refine ⟨fun i => ⟨?_,(normal_column_norm (Nrm y.1) (u.1 i)).trans (q.val.1.property i)⟩,?_,?_⟩
    · have fixed := lift_read_on_image (changeColumns (Nrm y.1).subtypeL)
        (changeColumns (Nrm y.1).orthogonalProjectionOnto) (normal_columns_read_back (Nrm y.1)) (u.1 i)
      exact (ambient_columns_read_back (Nrm y.1) (changeColumns (Nrm y.1).subtypeL (u.1 i))).symm.trans fixed
    · funext j
      have fixed := lift_read_on_image (liftPoly «D» (f := f) y.1) (compressPoly «D» (f := f) y.1)
        (compress_liftPoly «D» (f := f) y.1) (u.2 j)
      exact fixed
    · exact (liftedGood_iff (e := e) y u).mpr q.property

local notation "Ecoord" y:max => materialGoodCoordinates (e := e) (R := R) (hR := hR) («λ₀» := «λ₀») y

/-- On the literal zero-polynomial locus both presentations use the same
zero. No angular or polynomial evaluation has been discarded. -/
theorem materialGoodCoordinates_zero (y : Slo) (p : Sect y) :
    ((Ecoord y) p).val.2=0 ↔ p.val.2=0 := by
  constructor
  · intro small
    have restore := congrArg Prod.snd (lift_read (e := e) («λ₀» := «λ₀») (R := R) (hR := hR) y p)
    change (fun j => liftPoly «D» (f := f) y.1 (((Ecoord y) p).val.2 j))=p.val.2 at restore
    rw [small] at restore
    exact restore.symm.trans (by funext j; ext v; simp [liftPoly])
  · intro small
    change (fun j => compressPoly «D» (f := f) y.1 (p.val.2 j))=0
    rw [small]
    funext j
    ext v
    simp [compressPoly]

/-- The connectivity proved in the intrinsic normal and polynomial
coordinates gives the required genuine-path spheres in the material
coordinates, at the chosen enlarged endpoint in the same fiber. -/
theorem material_genuine_spheres_of_comparison (y : Slo) (paid : ((Ept y).value,(Ept y).poly)∈Good y)
    (hn : 100≤n) (inj : Injective (mfderiv IM 𝓘(ℝ,Amb) f y.1)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := IM) (code := code) «D» raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ sol)
    (compare : ∀ k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map (Pair y))) :
    SphereNullhomotopies (n+1) (TruePath y) := by
  have rel := (original_good_path_spheres_of_comparison (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 e.fourier b
    (fun i => R i y) g hn inj κ frames (fun i => hR i y) hf hsol compare).1
  apply Endpoint.genuine_spheres_of_relative_disks (Ept y) (Good y) paid
  exact relative_homeomorph (Ecoord y) ((Ept y).smallSpace (Good y))
    {w : IntGood y | w.val.2=0}
    (materialGoodCoordinates_zero (e := e) («λ₀» := «λ₀») (R := R) (hR := hR) y) (n+1) rel

/-- Start from the elected exact held window once. The polynomial samples
are chosen before the independent radii. Original relative comparison
at the resulting samples then produces a smooth bare endpoint together
with a uniform norm bound for solutions at every material and pulse mark. -/
theorem elect_smooth_from_original_comparison (ord : lo≤hi) (hn : 100≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (win : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ η : ℝ,0<η ∧ ∀ ε'∈Ioc 0 η,∃ E : Endp ε',
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0<radius i (y.1,y.2.val)) →
        (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε' y.1 y.2 E.fourier (fun i => radius i (y.1,y.2.val))))) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr) (L : ℝ),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          0<L ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ y : Slo,allFourRankThree (B (y.1,y.2.val))) ∧
          (∀ (k : Marks) (v : Nrm k.1),∃ t : G,‖t‖≤L*‖v‖ ∧
            ∃ Q : (originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
              (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε' k).ker,
            (Q : Old k.1)=heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
              (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε' g k (ProbeRetraction.original «D» k.1 t) ∧
            SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε' δ C code f (B (k.1,k.2.2.val)) k Q=v) := by
  obtain ⟨a,ha,elect⟩ := elect_prescribed_radii_endpoint (b := b) («D» := «D») (raw := raw) (z := z)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code)
    (seed := seed) (g := g) (by omega) hf hflag hsite hinner href imm win
  obtain ⟨b₀,κ,hb,_,frames⟩ := NativeExactHeldWindow.optional_frames «D» raw z sf ds b m ρ θ d g lo hi δ C code
    hn hf hflag hsite hinner win
  obtain ⟨_,_,a₀,_,ha₀,_,_,_,_,_,works,paid⟩ := win
  refine three_positive_windows ha hb ha₀ ?_
  intro ε' ea eb es epsAbs
  have smooth := (works ε' epsAbs).1
  have onto (k : Marks) := ((paid ε' es).2.2.2 k).1.1
  obtain ⟨E,threshold⟩ := elect ε' ea
  refine ⟨E,?_⟩
  intro radius rad hr compare
  let r (i : OldLine n) (y : Slo) := radius i (y.1,y.2.val)
  have rc (i) : Continuous (r i) := (rad i).continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))
  obtain ⟨μ,_,_,_,_,endpoint⟩ := threshold r rc hr
  apply smooth_small_of_genuine_path_spheres b «D» raw z m ρ sf θ d ds ε' δ C code seed g E μ r hr ord
    radius rc (fun _ _ => rfl) href imm rad hf hflag hsite hinner smooth onto
  intro y
  exact material_genuine_spheres_of_comparison (e := E) («λ₀» := μ) (R := r) (hR := hr) (g := g)
    y (endpoint μ le_rfl y) hn (imm y.1) κ (frames ε' eb) hf smooth (compare y)

/-- Fix one coupling and polynomial before prescribing the radii. Comparison
of the original good pair at each slow point gives a continuous path section
and smooth coefficients at every scale beyond the radius-dependent bound. -/
theorem choose_prescribed_radii_smooth_endpoint_of_original_comparison
    (hn : 100≤n) (ord : lo≤hi)
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hcut : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (full : NativeMainlineWindow (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z m ρ sf θ d ds b g lo hi δ C) (upper : ℝ) (hu : 0<upper) :
    ∃ ε∈Ioo 0 upper, ∃ κ : ℝ, 0<κ ∧
      NativeMainlineGeometry (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) «D» raw z m ρ sf θ d ds b g lo hi δ C ε κ ∧
      InstalledMixedFrames «D» raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b g «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
      ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε) ∧
      ∃ endpoint : Endp ε,
        let good := materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
          (code := code) (f := f) «D» raw z m ρ sf θ d ds ε δ C endpoint.fourier
        let held := originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
        let project := heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε g
        ∀ (radius : OldLine n → M × ℝ → ℝ) (rad : ∀ i, ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i))
          (positive : ∀ i (y : Slo), 0<radius i (y.1,y.2.val)),
          ∃ μ ηR : ℝ, 0<μ ∧ 0<ηR ∧ (∀ i (y : Slo),ηR<radius i (y.1,y.2.val)) ∧
            ∀ scale≥μ,
              let atPoint := materialEndpoint (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
                (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi)
                (f := f) (seed := seed) (e := endpoint) («λ₀» := scale)
                (fun i (w : Slo) => radius i (w.1,w.2.val)) positive
              (∀ y : Slo, ((atPoint y).value,(atPoint y).poly) ∈ good y) ∧
              ((∀ (y : Slo) (k : ℕ), 2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
                  (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
                    (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 endpoint.fourier
                    (fun i => radius i (y.1,y.2.val))))) →
              ∃ H : C(Slo,Variables (OldLine n) EC (endpoint.samples → G →L[ℝ] Amb)),
                (∀ y, (atPoint y).Admissible (good y) (H y)) ∧
                ∃ A : Slo → Arr, SmallEndpoint.Bare (n := n) (M := M) (pos := pos) (Nmin := Nmin)
                  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds ε δ C f radius A ∧
                  ∀ η : ℝ, 0<η → ∃ (O : Set (M × ℝ)) (B : M × ℝ → Arr) (L : ℝ),
                    IsOpen O ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ O ∧ 0<L ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B O ∧
                    (∀ y∈O, ∀ i, (∀ v, energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
                    (∀ y : Slo, ‖B (y.1,y.2.val)-A y‖<η ∧ allFourRankThree (B (y.1,y.2.val))) ∧
                    (∀ (k : Marks) (v : Nrm k.1), ∃ t : G, ‖t‖≤L*‖v‖ ∧ ∃ Q : (held k).ker,
                      (Q : Old k.1)=project k (ProbeRetraction.original «D» k.1 t) ∧
                      SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f (B (k.1,k.2.2.val)) k Q=v)) := by
  obtain ⟨ε,hε,κ,hκ,geometry,mixed,kernel,hs,paid,endpoint,thresholds⟩ :=
    choose_prescribed_radii_endpoint_with_solution (b := b) («D» := «D») (raw := raw) (z := z) (m := m)
      (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code)
      (lo := lo) (hi := hi) (f := f) (seed := seed) (g := g) (by omega : 11≤n) hf hflag hsite hcut href imm full upper hu
  refine ⟨ε,hε,κ,hκ,geometry,mixed,kernel,hs,endpoint,?_⟩
  intro good held project radius rad positive
  let restricted (i : OldLine n) (y : Slo) := radius i (y.1,y.2.val)
  have rc (i : OldLine n) : Continuous (restricted i) :=
    (rad i).continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨μ,ηR,hμ,hηR,floorRad,endpointGood⟩ := thresholds restricted rc positive
  refine ⟨μ,ηR,hμ,hηR,floorRad,?_⟩
  intro scale hscale atPoint
  refine ⟨endpointGood scale hscale,?_⟩
  intro compare
  have spheres (y : Slo) : SphereNullhomotopies (n+1)
      {p : C(unitInterval,Arr × (endpoint.samples → G →L[ℝ] Amb)) // (atPoint y).Genuine (good y) p} :=
    material_genuine_spheres_of_comparison (b := b) («D» := «D») (raw := raw) (z := z) (m := m)
      (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
      (lo := lo) (hi := hi) (f := f) (seed := seed) (e := endpoint) (g := g) («λ₀» := scale)
      (R := restricted) (hR := positive) y (endpointGood scale hscale y) hn (imm y.1) κ geometry.2.1
      hf hs (compare y)
  obtain ⟨H,admissible⟩ := material_section_of_genuine_paths (b := b) («D» := «D») (raw := raw) (z := z)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (lo := lo) (hi := hi) (f := f) (seed := seed) (g := g) (e := endpoint) («λ₀» := scale)
    (R := restricted) (hR := positive) ord rc href imm hf hflag hsite hcut hs paid spheres
  obtain ⟨A,hA⟩ := bare_of_path_section (b := b) («D» := «D») (raw := raw) (z := z) (m := m)
    (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (lo := lo) (hi := hi) (f := f) (seed := seed) (e := endpoint) («λ₀» := scale) (R := restricted)
    (hR := positive) radius rc (fun _ _ => rfl) href imm H H.continuous admissible
  refine ⟨H,admissible,A,hA,?_⟩
  intro η hη
  exact SmallEndpoint.smooth_small_endpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (code := code) b «D» raw z m ρ sf θ d ds ε δ C g f radius A ord hA
    href imm rad (fun y i => positive i y) hf hflag hsite hcut hs paid hη

/-- The smooth endpoint at a fixed coupling and a fixed geometry floor.
The selected finite Fourier family is shared by every prescribed radius. -/
def PrescribedRadiiSmoothAt (coupling floor : ℝ) : Prop :=
      NativeMainlineGeometry (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) «D» raw z m ρ sf θ d ds b g lo hi δ C coupling floor ∧
      InstalledMixedFrames «D» raw z sf ds b m ρ θ d lo hi δ C code seed coupling ∧
      KernelTransport.ActualKernelComparison b g «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) coupling ∧
      ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds coupling) ∧
      ∃ endpoint : Endp coupling,
        let good := materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
          (code := code) (f := f) «D» raw z m ρ sf θ d ds coupling δ C endpoint.fourier
        let held := originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C coupling
        let project := heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C coupling g
        ∀ (radius : OldLine n → M × ℝ → ℝ) (rad : ∀ i, ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i))
          (positive : ∀ i (y : Slo), 0<radius i (y.1,y.2.val)),
          ∃ μ ηR : ℝ, 0<μ ∧ 0<ηR ∧ (∀ i (y : Slo),ηR<radius i (y.1,y.2.val)) ∧
            ∀ scale≥μ,
              let atPoint := materialEndpoint (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
                (θ := θ) (d := d) (ds := ds) (ε := coupling) (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi)
                (f := f) (seed := seed) (e := endpoint) («λ₀» := scale)
                (fun i (w : Slo) => radius i (w.1,w.2.val)) positive
              (∀ y : Slo, ((atPoint y).value,(atPoint y).poly) ∈ good y) ∧
              ∃ H : C(Slo,Variables (OldLine n) EC (endpoint.samples → G →L[ℝ] Amb)),
                (∀ y, (atPoint y).Admissible (good y) (H y)) ∧
                ∃ A : Slo → Arr, SmallEndpoint.Bare (n := n) (M := M) (pos := pos) (Nmin := Nmin)
                  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds coupling δ C f radius A ∧
                  ∀ η : ℝ, 0<η → ∃ (O : Set (M × ℝ)) (B : M × ℝ → Arr) (L : ℝ),
                    IsOpen O ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ O ∧ 0<L ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B O ∧
                    (∀ y∈O, ∀ i, (∀ v, energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
                    (∀ y : Slo, ‖B (y.1,y.2.val)-A y‖<η ∧ allFourRankThree (B (y.1,y.2.val))) ∧
                    (∀ (k : Marks) (v : Nrm k.1), ∃ t : G, ‖t‖≤L*‖v‖ ∧ ∃ Q : (held k).ker,
                      (Q : Old k.1)=project k (ProbeRetraction.original «D» k.1 t) ∧
                      SmallEndpoint.weak «D» raw z m ρ sf θ d ds coupling δ C code f (B (k.1,k.2.2.val)) k Q=v)

section FiberElection



/-- The original terminal fiber with smooth endpoints on its own coupling,
normal ball and frame window for every positive upper bound. -/
def PrescribedRadiiSmoothFiber («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {f : M → ReferenceAmbient n}
    (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) : Prop :=
  let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := IM) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := IM) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := IM) (rewrittenList pos «D».name raw ρ θ base) «D».name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms «D».name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows IM (rewrittenList pos «D».name raw ρ θ base) (fundedReceiver «D».name) (Fin.last «D».beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n)
            (pos := pos) (Nmin := Nmin) (code := code) «D» 35 f₀ t b g ρ sf θ sw d ds lo hi C z m ∧
          NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code ∧
          TerminalMixedWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code seed r ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held ∧
          ∃ κ : ℝ, 0<κ ∧ ∀ upper : ℝ, 0<upper → ∃ ε∈Ioo 0 upper,
            PrescribedRadiiSmoothAt (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
              (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi)
              (f := f) (seed := seed) (g := g) ε κ ∧
            (∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r,
              TerminalFieldsAt «D» raw z m ρ sf θ d ds lo hi δ C code seed a ε) ∧
            ∀ (c x : M) (hx : x∈(extChartAt IM c).source) (v : Fin (n/20) → ℝ) (p : Icc lo hi),
              let y : HeldChartMark (CriticalEmbedding.E n) (n/20) := (extChartAt IM c x,v,p.val)
              let H := nativeIntegerHeldChart b c «D» raw z m ρ θ d ds δ C code ε
              ∃ U : Set (HeldChartMark (CriticalEmbedding.E n) (n/20)), IsOpen U ∧ y∈U ∧
                U⊆(extChartAt IM c).target ×ˢ univ ∧
                ∃ frame : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n,
                  (∀ i,ContDiffOn ℝ ∞ (frame i) U) ∧
                  (∀ t∈U, LinearIndependent ℝ (fun i => frame i t) ∧
                    Submodule.span ℝ (range fun i => frame i t)=(H t).ker) ∧
                  ∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r,
                    MixedFrameAtParameter seed a z.oldRows x y (frameOptionalRow «D» raw z sf ds b c frame)

end FiberElection
#print axioms changeColumns
#print axioms changeColumns_operator
#print axioms changeColumns_linear
#print axioms changeColumns_entry
#print axioms normal_column_norm
#print axioms normal_column_rank
#print axioms normal_columns_read_back
#print axioms ambient_columns_read_back
#print axioms relative_via_coordinates
#print axioms materialGoodCoordinates
#print axioms materialGoodCoordinates_zero
#print axioms material_genuine_spheres_of_comparison
#print axioms elect_smooth_from_original_comparison
#print axioms choose_prescribed_radii_smooth_endpoint_of_original_comparison
#print axioms PrescribedRadiiSmoothAt
#print axioms PrescribedRadiiSmoothFiber
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
