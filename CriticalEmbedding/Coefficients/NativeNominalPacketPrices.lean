import CriticalEmbedding.Coefficients.NativeCenteredPacketObservation

/-! The free nominal packet in its original chart.  The compact estimate is
made before the width, unwrapped pulse phase, row names and normal frame. -/

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Stress NativeStress Continuation Incidence Incidence.OldRows Incidence.FundedInventory
  Incidence.FundedGraph Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.PhysicalRegister Incidence.FundedBaseline DenseFundedCharacters DenseRewrittenFunding Installation
  Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.FiniteInstallationFamily
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Module
open scoped Manifold

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

variable (weight : Fin 4 → M → ℝ)
variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1)
variable (spray : SliceCoordinates.NativePhysicalSprayAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    («D» := «D») (code := code) (f := f) raw z m ρ sf θ d ds ε δ C
    (materialPulseInterval 4).2.1.le (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1) baseField)
  (parameter : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] (ReferenceAmbient n))) → ℝ)
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

local notation "Vel" => (Fin (n/20)→ℝ)
local notation "Host₀" => HeldChartMark Model (n/20)
local notation "Paid₀" => EuclideanSpace ℝ (Fin («D».beforePulse+1))
local notation "Obs₀" => (Paid₀×Amb)
local notation "RowCoord" => StressCoordinateModel n
local notation "Val₀" => ((RowCoord →L[ℝ] Paid₀)×(RowCoord →L[ℝ] Amb))
local notation "Φ" => masterSlowMap (fundedTorusAxis n) raw

variable (bounded : ∀ i x,|weight i x|≤1) (c : M)
  (j : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "chart₀" => extChartAt IM c
local notation "free₀" => freeMaterialPacket b «D» raw z m ρ sf θ d ds ε δ C code
  weight bounded materialRad baseField spray parameter c
local notation "join₀" => joinPacketOperators (P₀:=Paid₀) (W₀:=Amb)
  (chartMaterialStressFrame j b c).symm.toContinuousLinearMap
local notation "Ω₀" => (chart₀).target ×ˢ (univ : Set (Vel×ℝ))

/-- The entire nominal value uses no terminal history, correction scale or
choice of output coordinates in the material normal fiber. -/
def nominalPacketShape (p : Host₀) : Fibre →L[ℝ] Obs₀ := join₀ (free₀ p)

/-- The unscaled angular derivative at the very same mark, acting on all
material tangents and all stress coordinates. -/
def nominalPacketDerivative (p : Host₀) : Model →L[ℝ] Fibre →L[ℝ] Obs₀ :=
  let insert := (ContinuousLinearMap.inr ℝ Model (Vel×ℝ)).comp (ContinuousLinearMap.inl ℝ Vel ℝ)
  let speed := fderiv ℝ (Φ ∘ (chart₀).symm) p.1
  (join₀).comp ((fderiv ℝ free₀ p).comp (insert.comp speed))

local notation "C₀" => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
local notation "packetDerivative₀" => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j

theorem nominalPacket_smooth
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    ContDiffOn ℝ ∞ C₀ Ω₀ ∧ ContDiffOn ℝ ∞ packetDerivative₀ Ω₀ := by
  have ss := freeMaterialPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code weight bounded materialRad
    baseField spray parameter c smooth hf hd hsf hds solved
  have oo : IsOpen Ω₀ := (isOpen_extChartAt_target (I:=IM) c).prod isOpen_univ
  have ds₀ : ContDiffOn ℝ ∞ (fderiv ℝ free₀) Ω₀ := ss.fderiv_of_isOpen oo (by simp)
  have phi : ContDiffOn ℝ ∞ (Φ ∘ (chart₀).symm) (chart₀).target :=
    ((masterSlowMap_smooth (fundedTorusAxis n) raw hf).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have pull : MapsTo (Prod.fst : Host₀→Model) Ω₀ (chart₀).target := fun _ hz => hz.1
  have dphi : ContDiffOn ℝ ∞ (fun p : Host₀ => fderiv ℝ (Φ ∘ (chart₀).symm) p.1) Ω₀ :=
    (phi.fderiv_of_isOpen (isOpen_extChartAt_target (I:=IM) c) (by simp)).comp contDiff_fst.contDiffOn pull
  constructor
  · exact (join₀).contDiff.comp_contDiffOn ss
  · exact contDiffOn_const.clm_comp (ds₀.clm_comp (contDiffOn_const.clm_comp dphi))

/-- The whole ambient full shape and the unscaled angular derivative have one
finite-order price on a compact material chart and both closed phase intervals.
The price is chosen before any output frame or transfer history. -/
theorem nominalPacket_compact_jets (order : ℕ)
    {J : Type*} [Fintype J] (chart : J→M) (K : J→Set M)
    (compact : ∀ i, IsCompact (K i)) (inside : ∀ i,K i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    let A := fun i => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    let P := fun i => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    ∃ price>0,∀ i (x : M),x∈K i → ∀ a∈Metric.closedBall (0:Vel) Real.pi,
      ∀ t∈Icc (-Real.pi) Real.pi,∀ k≤order,
      let w : Host₀ := ((extChartAt IM (chart i)) x,a,t)
      ‖iteratedFDeriv ℝ k (A i) w‖≤price ∧ ‖iteratedFDeriv ℝ k (P i) w‖≤price := by
  intro A P
  let box := Metric.closedBall (0:Vel) Real.pi ×ˢ Icc (-Real.pi) Real.pi
  let B (i : J) : Set Host₀ := ((extChartAt IM (chart i)) '' K i) ×ˢ box
  let U (i : J) : Set Host₀ := (extChartAt IM (chart i)).target ×ˢ univ
  have comp (i : J) : IsCompact (B i) :=
    ((compact i).image_of_continuousOn ((continuousOn_extChartAt (I:=IM) (chart i)).mono (inside i))).prod
      ((isCompact_closedBall _ _).prod isCompact_Icc)
  have opened (i : J) : IsOpen (U i) :=
    (isOpen_extChartAt_target (I:=IM) (chart i)).prod isOpen_univ
  have sub (i : J) : B i⊆U i := by
    rintro w ⟨⟨x,hx,same⟩,_⟩
    refine ⟨?_,mem_univ _⟩
    rw [←same]
    exact (extChartAt IM (chart i)).map_source (inside i hx)
  have reg (i : J) : ContDiffOn ℝ ∞ (A i) (U i) ∧ ContDiffOn ℝ ∞ (P i) (U i) :=
    nominalPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j smooth hf hd hsf hds solved
  obtain ⟨p,hp,hA⟩ := compactChartFiniteOrders order A B U comp opened sub
    (fun i => (reg i).1.of_le (by simp))
  obtain ⟨q,hq,hP⟩ := compactChartFiniteOrders order P B U comp opened sub
    (fun i => (reg i).2.of_le (by simp))
  refine ⟨max p q,hp.trans_le (le_max_left _ _),?_⟩
  intro i x hx a ha t ht k hk w
  have mem : w∈B i := ⟨⟨x,hx,rfl⟩,ha,ht⟩
  exact ⟨(hA i k hk w mem).trans (le_max_left _ _),(hP i k hk w mem).trans (le_max_right _ _)⟩

/-- The same jets read in any orthonormal normal coordinates and in any actual
row ordering. The output map is frozen at the tested point. -/
theorem nominalPacket_frozen_output_jets (order : ℕ)
    {J : Type*} [Fintype J] (chart : J→M) (K : J→Set M)
    (compact : ∀ i, IsCompact (K i)) (inside : ∀ i,K i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    let A := fun i => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    let P := fun i => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    ∃ price>0,∀ i (x : M),x∈K i → ∀ a∈Metric.closedBall (0:Vel) Real.pi,
      ∀ t∈Icc (-Real.pi) Real.pi,∀ k≤order,
      let w : Host₀ := ((extChartAt IM (chart i)) x,a,t)
      ∀ {h : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
        (frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x) (dirs : Fin k→Host₀)
        (u : Model) (Q : Fibre),
      let carrier := completeObservationMap names (Nrm x) frame
      let cost := price*(∏ l,‖dirs l‖)
      ‖carrier (((iteratedFDeriv ℝ k (A i) w) dirs) Q)‖≤cost*‖Q‖ ∧
        ‖carrier ((((iteratedFDeriv ℝ k (P i) w) dirs) u) Q)‖≤cost*‖u‖*‖Q‖ := by
  intro A P
  obtain ⟨p,hp,all⟩ := nominalPacket_compact_jets b «D» raw z m ρ sf θ d ds ε δ C code weight
    Radii baseField spray parameter bounded j order chart K compact inside smooth hf hd hsf hds solved
  let cap := completePacketOutputBound «D».beforePulse ((2*n-1)-n)
  have pos : 0<cap := completePacketOutputBound_pos _ _
  refine ⟨cap*p,mul_pos pos hp,?_⟩
  intro i x hx a ha t ht k hk w h names frame dirs u Q carrier cost
  have price := all i x hx a ha t ht k hk
  let factor := ∏ l,‖dirs l‖
  have nn : 0≤factor := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have row : ‖carrier‖≤cap := (completeObservationMap_norm_le names (Nrm x) frame).trans_eq
    (completeObservationBound_eq_output names)
  let Aval := (iteratedFDeriv ℝ k (A i) w) dirs
  let Pval := (iteratedFDeriv ℝ k (P i) w) dirs
  have hA : ‖Aval‖≤p*factor := ((iteratedFDeriv ℝ k (A i) w).le_opNorm dirs).trans
    (mul_le_mul_of_nonneg_right price.1 nn)
  have hP : ‖Pval‖≤p*factor := ((iteratedFDeriv ℝ k (P i) w).le_opNorm dirs).trans
    (mul_le_mul_of_nonneg_right price.2 nn)
  have measure (v : Obs₀) {bound : ℝ} (good : ‖v‖≤bound) : ‖carrier v‖≤cap*bound :=
    (carrier.le_opNorm v).trans (mul_le_mul row good (norm_nonneg _) pos.le)
  have vA := (Aval.le_opNorm Q).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg Q))
  have vP := (Pval.le_opNorm u).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg u))
  have vPQ := ((Pval u).le_opNorm Q).trans (mul_le_mul_of_nonneg_right vP (norm_nonneg Q))
  constructor
  · calc
      _ ≤ cap*((p*factor)*‖Q‖) := measure (Aval Q) vA
      _ = cost*‖Q‖ := by dsimp only [cost,factor]; ring
  · calc
      _ ≤ cap*((p*factor*‖u‖)*‖Q‖) := measure (Pval u Q) vPQ
      _ = cost*‖u‖*‖Q‖ := by dsimp only [cost,factor]; ring

local notation:max "pulseMark" x:arg t:arg => weightPulseMark (fun i => weight i (x)) (fun i => bounded i (x)) (t)

/-- Period reduction of a real pulse phase, including both endpoints of
the chosen closed real interval. -/
def nominalPulseRepresentative (t : ℝ) : ℝ := (t : Real.Angle).toReal

private theorem nominalPulseRepresentative_period (t : ℝ) :
    ∃ k : ℤ,t=nominalPulseRepresentative t+(k:ℝ)*(2*Real.pi) := by
  let s := nominalPulseRepresentative t
  have equal : (t:Real.Angle)=(s:Real.Angle) := (Real.Angle.coe_toReal _).symm
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp equal
  refine ⟨k,?_⟩
  change t=s+(k:ℝ)*(2*Real.pi)
  rw [mul_comm (k:ℝ)]
  linarith only [hk]

theorem nominalPulseRepresentative_mem (t : ℝ) :
    nominalPulseRepresentative t∈Icc (-Real.pi) Real.pi :=
  ⟨(Real.Angle.neg_pi_lt_toReal _).le,Real.Angle.toReal_le_pi _⟩

theorem nominalPulseRepresentative_mark (x : M) (t : ℝ) :
    pulseMark x (nominalPulseRepresentative t)=pulseMark x t := by
  let s := nominalPulseRepresentative t
  obtain ⟨k,hk⟩ := nominalPulseRepresentative_period t
  have per : Periodic (fun z : ℝ => pulseMark x z) (2*Real.pi) := by
    intro u
    apply Subtype.ext
    change Real.sqrt (pulseWeightSquare (fun i => weight i x,u+2*Real.pi))=
      Real.sqrt (pulseWeightSquare (fun i => weight i x,u))
    rw [pulseWeightSquare_periodic _ u]
  exact ((congrArg (fun z : ℝ => pulseMark x z) hk).trans (per.int_mul k s)).symm

/-- The entire free packet and its full Fréchet derivative agree at
the canonical scalar phase and the closed representative. Translation
acts identically on every spatial and angular tangent. -/
theorem freeMaterialPacket_on_closed_representative (t : ℝ) :
    ∀ (u : Model) (a : Vel),
      free₀ (u,a,nominalPulseRepresentative t)=free₀ (u,a,t) ∧
      fderiv ℝ free₀ (u,a,nominalPulseRepresentative t)=fderiv ℝ free₀ (u,a,t) := by
  let s := nominalPulseRepresentative t
  obtain ⟨k,hk⟩ := nominalPulseRepresentative_period t
  let T : ℝ := (k:ℝ)*(2*Real.pi)
  let shift : Host₀ := (0,0,T)
  have per (u : Model) (a : Vel) :=
    freeMaterialPacket_periodic b «D» raw z m ρ sf θ d ds ε δ C code weight bounded materialRad
      baseField spray parameter c u a
  have translate (y : Host₀) : free₀ (y+shift)=free₀ y := by
    rcases y with ⟨u,a,pulse⟩
    change free₀ (u+0,a+0,pulse+T)=free₀ (u,a,pulse)
    simpa only [add_zero] using (per u a).int_mul k pulse
  have fEq : (fun y : Host₀ => free₀ (y+shift))=free₀ := funext translate
  intro u a
  have move : (u,a,s)+shift=(u,a,t) := by
    change (u+0,a+0,s+T)=(u,a,t)
    simpa only [add_zero] using congrArg (fun p : ℝ => (u,a,p)) hk.symm
  constructor
  · calc
      _ = free₀ ((u,a,s)+shift) := (translate _).symm
      _ = free₀ (u,a,t) := congrArg free₀ move
  · have got := fderiv_comp_add_right (𝕜:=ℝ) (f:=free₀) (x:=(u,a,s)) shift
    rwa [fEq,move] at got

/-- Equality of the complete nominal pair used by the sampling guard.
It holds before a material output basis or a particular row is chosen. -/
theorem nominalPacket_on_closed_representative (u : Model) (a : Vel) (t : ℝ) :
    (C₀ (u,a,nominalPulseRepresentative t),packetDerivative₀ (u,a,nominalPulseRepresentative t))=
      (C₀ (u,a,t),packetDerivative₀ (u,a,t)) := by
  obtain ⟨A,D₁⟩ := freeMaterialPacket_on_closed_representative b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c t u a
  apply Prod.ext
  · exact congrArg join₀ A
  · let insert := (ContinuousLinearMap.inr ℝ Model (Vel×ℝ)).comp (ContinuousLinearMap.inl ℝ Vel ℝ)
    let speed := fderiv ℝ (Φ ∘ (chart₀).symm) u
    exact congrArg (fun T : Host₀→L[ℝ] Val₀ => (join₀).comp (T.comp (insert.comp speed))) D₁

/-- Derivatives of every order agree after moving the pulse by its full
integer period. The argument translates the whole ambient domain, including
the spatial and angular variables. It differentiates the unwrapped packet. -/
theorem nominalPacket_pulse_jet_eq (k : ℕ) (u : Model) (a : Vel) (t : ℝ) :
    iteratedFDeriv ℝ k C₀ (u,a,nominalPulseRepresentative t)=iteratedFDeriv ℝ k C₀ (u,a,t) ∧
    iteratedFDeriv ℝ k packetDerivative₀ (u,a,nominalPulseRepresentative t)=iteratedFDeriv ℝ k packetDerivative₀ (u,a,t) := by
  let t₀ := nominalPulseRepresentative t
  obtain ⟨l,cover⟩ := nominalPulseRepresentative_period t
  let shift : Host₀ := (0,0,(l:ℝ)*(2*Real.pi))
  have free (y : Host₀) : free₀ (y+shift)=free₀ y := by
    rcases y with ⟨u₁,a₁,p₁⟩
    change free₀ (u₁+0,a₁+0,p₁+(l:ℝ)*(2*Real.pi))=free₀ (u₁,a₁,p₁)
    simpa only [add_zero] using (freeMaterialPacket_periodic b «D» raw z m ρ sf θ d ds ε δ C code
      weight bounded materialRad baseField spray parameter c u₁ a₁).int_mul l p₁
  have dFree (y : Host₀) : fderiv ℝ free₀ (y+shift)=fderiv ℝ free₀ y := by
    have hf := fderiv_comp_add_right (𝕜:=ℝ) (f:=free₀) (x:=y) shift
    rw [show (fun y : Host₀ => free₀ (y+shift))=free₀ from funext free] at hf
    exact hf.symm
  have vShift (y : Host₀) : C₀ (y+shift)=C₀ y := congrArg join₀ (free y)
  let insert := (ContinuousLinearMap.inr ℝ Model (Vel×ℝ)).comp (ContinuousLinearMap.inl ℝ Vel ℝ)
  have jShift (y : Host₀) : packetDerivative₀ (y+shift)=packetDerivative₀ y := by
    change (join₀).comp ((fderiv ℝ free₀ (y+shift)).comp (insert.comp
      (fderiv ℝ (Φ ∘ (chart₀).symm) (y.1+0))))=
      (join₀).comp ((fderiv ℝ free₀ y).comp (insert.comp (fderiv ℝ (Φ ∘ (chart₀).symm) y.1)))
    rw [add_zero,dFree]
  have move : (u,a,t₀)+shift=(u,a,t) := by
    change (u+0,a+0,t₀+(l:ℝ)*(2*Real.pi))=(u,a,t)
    simpa only [add_zero] using congrArg (fun p : ℝ => (u,a,p)) cover.symm
  have value := iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=C₀) k shift (u,a,t₀)
  have derivative := iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=packetDerivative₀) k shift (u,a,t₀)
  rw [show (fun y : Host₀ => C₀ (y+shift))=C₀ from funext vShift,move] at value
  rw [show (fun y : Host₀ => packetDerivative₀ (y+shift))=packetDerivative₀ from funext jShift,move] at derivative
  exact ⟨value,derivative⟩

/-- The same earlier price controls every actual unwrapped pulse phase
of a later history, even at a cut of the principal pulse representative. -/
theorem nominalPacket_unrestricted_pulse_jets (order : ℕ)
    {J : Type*} [Fintype J] (chart : J→M) (K : J→Set M)
    (compact : ∀ i, IsCompact (K i)) (inside : ∀ i,K i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    let A := fun i => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    let P := fun i => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    ∃ price>0,∀ i (x : M),x∈K i → ∀ a∈Metric.closedBall (0:Vel) Real.pi,
      ∀ t : ℝ,∀ k≤order,
      let w : Host₀ := ((extChartAt IM (chart i)) x,a,t)
      ∀ {h : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
        (frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x) (dirs : Fin k→Host₀)
        (u : Model) (Q : Fibre),
      let carrier := completeObservationMap names (Nrm x) frame
      let cost := price*(∏ l,‖dirs l‖)
      ‖carrier (((iteratedFDeriv ℝ k (A i) w) dirs) Q)‖≤cost*‖Q‖ ∧
        ‖carrier ((((iteratedFDeriv ℝ k (P i) w) dirs) u) Q)‖≤cost*‖u‖*‖Q‖ := by
  intro A P
  obtain ⟨price,pos₀,all⟩ := nominalPacket_frozen_output_jets b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded j order chart K compact inside smooth hf hd hsf hds solved
  refine ⟨price,pos₀,?_⟩
  intro i x hx a ha t k hk w h names frame dirs u Q carrier cost
  let p := (extChartAt IM (chart i)) x
  let t₀ := nominalPulseRepresentative t
  have eq := nominalPacket_pulse_jet_eq b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
    spray parameter bounded (chart i) j k p a t
  change iteratedFDeriv ℝ k (A i) (p,a,t₀)=iteratedFDeriv ℝ k (A i) w ∧
    iteratedFDeriv ℝ k (P i) (p,a,t₀)=iteratedFDeriv ℝ k (P i) w at eq
  have base := all i x hx a ha t₀ (nominalPulseRepresentative_mem t) k hk names frame dirs u Q
  change ‖carrier (((iteratedFDeriv ℝ k (A i) (p,a,t₀)) dirs) Q)‖≤cost*‖Q‖ ∧
    ‖carrier ((((iteratedFDeriv ℝ k (P i) (p,a,t₀)) dirs) u) Q)‖≤cost*‖u‖*‖Q‖ at base
  rwa [eq.1,eq.2] at base

/-- A single pair of full operator bounds applies at every actual pulse phase and
in any subsequently chosen orthonormal output frame. The angle is the centered
angle of the material history for any positive terminal width. -/
theorem nominalPacket_complete_first_price
    {J : Type*} [Fintype J] (chart : J→M) (K : J→Set M)
    (compact : ∀ i,IsCompact (K i)) (inside : ∀ i,K i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    let A := fun i => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    let P := fun i => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    ∃ K₁>0,∀ (s:TerminalMetricBudget.Scale) (i:J) (x:M),x∈K i → ∀ t:ℝ,
      let w : Host₀ := ((extChartAt IM (chart i)) x,centeredMaterialAngle Φ (s:ℝ) x,t)
      ∀ {h:ℕ} (names:Fin h≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)))
        (frame:CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x),
      let carrier := completeObservationMap names (Nrm x) frame
      ‖carrier.comp (A i w)‖≤K₁ ∧
      ‖((ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h)) carrier).comp (P i w)‖≤K₁ := by
  intro A P
  obtain ⟨price,pos₁,all⟩ := nominalPacket_compact_jets b «D» raw z m ρ sf θ d ds ε δ C code weight
    Radii baseField spray parameter bounded j 0 chart K compact inside smooth hf hd hsf hds solved
  let cap := completePacketOutputBound «D».beforePulse ((2*n-1)-n)
  have pos₂ : 0<cap := completePacketOutputBound_pos _ _
  refine ⟨cap*price,mul_pos pos₂ pos₁,?_⟩
  intro s i x hx t w h names frame carrier
  let a := centeredMaterialAngle Φ (s:ℝ) x
  have ha : a∈Metric.closedBall 0 Real.pi := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using centeredMaterialAngle_bound Φ (s:ℝ) x
  let w₀ : Host₀ := ((extChartAt IM (chart i)) x,a,nominalPulseRepresentative t)
  have base : ‖A i w₀‖≤price ∧ ‖P i w₀‖≤price := by
    simpa only [norm_iteratedFDeriv_zero] using
      all i x hx a ha (nominalPulseRepresentative t) (nominalPulseRepresentative_mem t) 0 (Nat.zero_le _)
  have same : (A i w₀,P i w₀)=(A i w,P i w) :=
    nominalPacket_on_closed_representative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray
      parameter bounded (chart i) j ((extChartAt IM (chart i)) x) a t
  have val := congrArg Prod.fst same
  have jet := congrArg Prod.snd same
  change A i w₀=A i w at val
  change P i w₀=P i w at jet
  rw [val,jet] at base
  have fc : ‖carrier‖≤cap := (completeObservationMap_norm_le names (Nrm x) frame).trans_eq
    (completeObservationBound_eq_output names)
  let post := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h)) carrier
  have pc : ‖post‖≤‖carrier‖ := post.opNorm_le_bound (norm_nonneg _) (fun T => carrier.opNorm_comp_le T)
  exact ⟨(carrier.opNorm_comp_le _).trans (mul_le_mul fc base.1 (norm_nonneg _) pos₂.le),
    (post.opNorm_comp_le _).trans (mul_le_mul (pc.trans fc) base.2 (norm_nonneg _) pos₂.le)⟩

#print axioms nominalPacketShape
#print axioms nominalPacketDerivative
#print axioms nominalPacket_smooth
#print axioms nominalPacket_compact_jets
#print axioms nominalPacket_frozen_output_jets
#print axioms nominalPulseRepresentative
#print axioms nominalPulseRepresentative_mem
#print axioms nominalPulseRepresentative_mark
#print axioms freeMaterialPacket_on_closed_representative
#print axioms nominalPacket_on_closed_representative
#print axioms nominalPacket_pulse_jet_eq
#print axioms nominalPacket_unrestricted_pulse_jets
#print axioms nominalPacket_complete_first_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
