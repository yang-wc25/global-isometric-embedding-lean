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
