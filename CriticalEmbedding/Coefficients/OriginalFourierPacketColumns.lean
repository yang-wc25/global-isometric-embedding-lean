import CriticalEmbedding.Coefficients.OriginalPrimitiveFrames
import CriticalEmbedding.Coefficients.NativeShapePrelude
import CriticalEmbedding.Coefficients.InstalledReferenceFourier
import CriticalEmbedding.Installation.TerminalShapeBudget

/-! # Actual packet harmonics on the original primitive tensors

The coefficient-energy column and the two physical sine/cosine pairs
give the same acceleration. Here the angle is the physical phase at
positive radius and the coefficients come from the very same registered
normal spray. The held master uses its three actual real phase functions. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.NativeStress

open Set Matrix Function Bundle Manifold GlobalEmbedding.Paper Module Submodule
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph Incidence.PhysicalRegister
  Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection Incidence.FundedBaseline
  DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow Installation.TerminalShapeBudget
  Installation.TerminalMetricBudget
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances CriticalEmbedding.Coefficients.NativeShapePrelude

section Waves

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem double_physical_angle (t : ℝ) : (2 : ℕ) • (t : Real.Angle) = ((2*t : ℝ) : Real.Angle) := by
  rw [← Real.Angle.coe_nsmul,two_nsmul,two_mul]

private theorem harmonic_single_expansion (t : ℝ) :
    fourHarmonicColumn (t : Real.Angle) =
      (Real.cos t • EuclideanSpace.single 0 (1:ℝ) + Real.sin t • EuclideanSpace.single 1 (1:ℝ)) +
      (Real.cos (2*t) • EuclideanSpace.single 2 (1:ℝ) + Real.sin (2*t) • EuclideanSpace.single 3 (1:ℝ)) := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [fourHarmonicColumn,double_physical_angle,EuclideanSpace.single,PiLp.single_apply]

/-- Both frequencies with their physical acceleration coefficients.
In particular the second one uses the factor two of the stored
energy-coordinate normalization. -/
theorem packetWave_eq_energyColumn (B : FourEnergy →L[ℝ] Y) (t : ℝ) :
    trigWave Finset.univ TerminalFourierData.harmonicOrder (pairCos B) (pairSin B)
      (fun k => (k : ℝ)*t) = B (accelerationEnergyCoordinates (fourHarmonicColumn (t : Real.Angle))) := by
  rw [harmonic_single_expansion]
  simp only [map_add,map_smul,accelerationEnergyCoordinates_single]
  norm_num [trigWave,Fin.sum_univ_two,pairCos,pairSin,TerminalFourierData.harmonicOrder,
    energyReadScale,residualFrequency]

theorem packetWave_hasDerivAt (B : FourEnergy →L[ℝ] Y) (t : ℝ) :
    HasDerivAt (fun u => trigWave Finset.univ TerminalFourierData.harmonicOrder (pairCos B) (pairSin B)
      (fun k => (k : ℝ)*u)) (B (accelerationEnergyCoordinates (fourHarmonicVelocity (t : Real.Angle)))) t := by
  simp_rw [packetWave_eq_energyColumn]
  exact (B.comp accelerationEnergyCoordinates.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t
    (fourHarmonicColumn_hasDerivAt t)

end Waves

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)

/-- These are the literal updated fields occurring in the selected
terminal four-part installation, at its chosen pulse and parameter. -/
def selectedPacketTable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) {X Pulse : Type*} (point : X → M) (pulse : X → Pulse)
    (a : NormalCoefficientParameters n) :
    TerminalFourierData (Register n) (OldLabel n) (PublicMode n) X
      (fun u => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (point u)) :=
  let P : OldLine n → (u : X) → FourEnergy →L[ℝ] normalSpace (I := IM) f (point u) :=
    terminalSpray (n := n) (M := M) (f := f) seed point pulse a
  let T := nativeFourierTable (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) D raw z seed point
  {T with
    cosAccel := fun l x => pairCos (P l x)
    sinAccel := fun l x => pairSin (P l x)}

def packetResidualWave {X Pulse : Type*} (point : X → M) (pulse : X → Pulse)
    (a : NormalCoefficientParameters n) (w : X) (s : ℝ) (l : OldLine n) : Nrm (point w) :=
  let T := selectedPacketTable D raw z seed point pulse a
  trigWave Finset.univ TerminalFourierData.harmonicOrder (T.cosAccel l w) (T.sinAccel l w)
    (fun k => (k : ℝ)*(T.read (T.residualRow l) w/s))

theorem packetResidualWave_original {X Pulse : Type*} (point : X → M) (pulse : X → Pulse)
    (a : NormalCoefficientParameters n) (w : X) (s : ℝ) (l : OldLine n) :
    packetResidualWave D raw z seed point pulse a w s l =
      terminalFourierVector z (fun j => (terminalSpray seed point pulse a j w).toLinearMap)
        (physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s (point w)) l := by
  unfold packetResidualWave
  dsimp only [selectedPacketTable]
  unfold terminalFourierVector
  rw [packetWave_eq_energyColumn,oldAngle_on_material (fundedTorusAxis n) z raw l s (point w)]
  exact congrArg (fun r : ℝ => terminalSpray seed point pulse a l w
    (accelerationEnergyCoordinates (fourHarmonicColumn (r/s : ℝ))))
      (nativeFourierTable_old_phase D raw z seed point l w)

theorem packetResidualWave_original_ambient {X Pulse : Type*} (point : X → M) (pulse : X → Pulse)
    (a : NormalCoefficientParameters n) (w : X) (s : ℝ) (l : OldLine n) :
    (packetResidualWave D raw z seed point pulse a w s l : ReferenceAmbient n) =
      seed.deformed a l (point w) (accelerationEnergyCoordinates
        (fourHarmonicColumn (markedIntegerAngle (z.oldRows l)
          (physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s (point w))))) := by
  rw [packetResidualWave_original]
  exact terminalSpray_same_parameter seed point pulse a l w _

set_option backward.isDefEq.respectTransparency false in
/-- The phase at positive scale keeps its full base value in this
chart and reads the same integer character as the paid mark. -/
theorem packet_native_phase {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Pulse : Type*} (point : X → M) (pulse : X → Pulse) (a : NormalCoefficientParameters n)
    (c : X) (s : {r : ℝ // 0<r}) (y : X) (l : OldLine n) :
    let T := selectedPacketTable D raw z seed point pulse a
    let x := c+(s:ℝ) • y
    (nativePhase (T.read (T.residualRow l)) c s y : Real.Angle) =
      markedIntegerAngle (z.oldRows l) (physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s (point x)) := by
  intro T x
  rw [oldAngle_on_material (fundedTorusAxis n) z raw l s (point x)]
  apply congrArg (fun t : ℝ => (t : Real.Angle))
  change (s:ℝ)⁻¹ * (nativeFourierTable D raw z seed point).read ((nativeFourierTable D raw z seed point).residualRow l) x = _
  rw [nativeFourierTable_old_phase D raw z seed point l x]
  exact inv_mul_eq_div _ _

variable (sf : OldLine n → M → ℝ) (ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))

set_option backward.isDefEq.respectTransparency false in
/-- Every original primitive receives the two actual physical modes of
each selected label, with its mask and chart square coefficient. -/
theorem original_residual_packet_columns {X Pulse : Type*} (point : X → M) (pulse : X → Pulse)
    (a : NormalCoefficientParameters n) (u : X) (s : ℝ) {c : M}
    (hx : point u ∈ (extChartAt IM c).source) (h : Fin ((n+1).choose 2)) :
    let x := point u
    let angles := physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x
    let B : OldLine n → FourEnergy →ₗ[ℝ] Nrm x := fun l => (terminalSpray seed point pulse a l u).toLinearMap
    originalFourierResidual (I := IM) D raw z sf ds x B angles (originalPrimitiveStress (I := IM) b hx h) =
      ∑ l, (installedOptionalMask D sf ds l x *
        materialSquareRow ((materialCoframe (I := IM) b hx).equivFun (terminalCovector D raw z x l)) h) •
          packetResidualWave D raw z seed point pulse a u s l := by
  intro x angles B
  rw [originalPrimitive_residual]
  simp only [residualPrimitiveColumn,packetResidualWave_original]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Actual weak contribution to the material acceleration at an
arbitrary original tangent product. -/
theorem original_residual_packet_product {X Pulse : Type*} (point : X → M) (pulse : X → Pulse)
    (a : NormalCoefficientParameters n) (y : X) (s : ℝ) (v w : TangentSpace IM (point y)) :
    let x := point y
    let angles := physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x
    let B : OldLine n → FourEnergy →ₗ[ℝ] Nrm x := fun l => (terminalSpray seed point pulse a l y).toLinearMap
    originalFourierResidual (I := IM) D raw z sf ds x B angles (stressProductProbe (I := IM) x v w) =
      ∑ l, ((terminalCovector D raw z x l v * terminalCovector D raw z x l w) *
        installedOptionalMask D sf ds l x) • packetResidualWave D raw z seed point pulse a y s l := by
  intro x angles B
  rw [originalFourierResidual_apply]
  simp only [originalSquare_product,packetResidualWave_original]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm (installedOptionalMask D sf ds l x)]

/-- The three packet phases are the original real first primary,
second primary, and their sum as scalar functions. -/
theorem packet_three_master_phases {X Pulse : Type*} (point : X → M) (pulse : X → Pulse)
    (a : NormalCoefficientParameters n) (l : PublicMode n) (k : Fin 3) :
    let T := selectedPacketTable D raw z seed point pulse a
    T.read (T.masterRow (l,k)) =
      (![publicScalar (fundedTorusAxis n) z raw l.1 l.2 0,
         publicScalar (fundedTorusAxis n) z raw l.1 l.2 1,
         publicScalar (fundedTorusAxis n) z raw l.1 l.2 0 + publicScalar (fundedTorusAxis n) z raw l.1 l.2 1] k) ∘ point := by
  intro T
  funext w
  have h₀ : T.read (T.primaryU l) w = publicScalar (fundedTorusAxis n) z raw l.1 l.2 0 (point w) :=
    nativeFourierTable_public_phase D raw z seed point l 0 w
  have h₁ : T.read (T.primaryV l) w = publicScalar (fundedTorusAxis n) z raw l.1 l.2 1 (point w) :=
    nativeFourierTable_public_phase D raw z seed point l 1 w
  fin_cases k
  · exact h₀
  · exact h₁
  · have ha := (T.physicalReading 1 w).map_add (T.primaryU l) (T.primaryV l)
    change T.read (T.primaryU l + T.primaryV l) w / 1 =
      T.read (T.primaryU l) w / 1 + T.read (T.primaryV l) w / 1 at ha
    change T.read (T.primaryU l + T.primaryV l) w =
      publicScalar (fundedTorusAxis n) z raw l.1 l.2 0 (point w) +
      publicScalar (fundedTorusAxis n) z raw l.1 l.2 1 (point w)
    simpa only [div_one,h₀,h₁] using ha

variable {Pulse : Type*} (pulse : M → Pulse) (a : NormalCoefficientParameters n)
local notation "Tphys" => selectedPacketTable D raw z seed (id : M → M) pulse a
local notation "physicalAngles" s:max x:max => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x
local notation "sourceFields" => publicScalar (fundedTorusAxis n) z raw

/-- Each of the three physical master labels makes one signed
contribution to the original stress, with its own true differential. -/
def packetMasterStress (s : ℝ) (x : M) (l : PublicMode n) (k : Fin 3) (Q : Old x) : ℝ :=
  let φ : M → ℝ := (Tphys).read ((Tphys).masterRow (l,k))
  (-(Real.cos (φ x / s))) * originalSquare (I := IM) x (mvfderiv IM φ x) Q

theorem packetMasterStress_group (s : ℝ) (x : M) (l : PublicMode n) (Q : Old x) :
    let angles (e g i) (u : M) := publicAngle (fundedTorusAxis n) z.elementary e g i (physicalAngles s u)
    originalPublicHarmonic (I := IM) (id : M → M) angles sourceFields (0,x) l.1 l.2 Q =
      ∑ k, packetMasterStress D raw z seed pulse a s x l k Q := by
  intro angles
  let u := sourceFields l.1 l.2 0
  let v := sourceFields l.1 l.2 1
  have h (k : Fin 3) : (Tphys).read ((Tphys).masterRow (l,k)) = ![u,v,u+v] k := by
    simpa only [Function.comp_id] using packet_three_master_phases D raw z seed (id : M → M) pulse a l k
  have ha : angles l.1 l.2 0 x = ((u x/s : ℝ) : Real.Angle) :=
    publicAngle_physical (fundedTorusAxis n) z raw l.1 l.2 0 s x
  have hb : angles l.1 l.2 1 x = ((v x/s : ℝ) : Real.Angle) :=
    publicAngle_physical (fundedTorusAxis n) z raw l.1 l.2 1 s x
  simp only [originalPublicHarmonic,id_eq,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,ha,hb,← Real.Angle.coe_add,Real.Angle.cos_coe,← add_div]
  simp [packetMasterStress,h,Fin.sum_univ_succ,u,v,add_assoc]
  ring

/-- Every primitive column of a single master entry is the original
square of the signed physical covector. -/
theorem packetMasterStress_primitive (s : ℝ) {c x : M} (hx : x ∈ (extChartAt IM c).source)
    (l : PublicMode n) (k : Fin 3) (h : Fin ((n+1).choose 2)) :
    let φ := (Tphys).read ((Tphys).masterRow (l,k))
    packetMasterStress D raw z seed pulse a s x l k (originalPrimitiveStress (I := IM) b hx h) =
      -Real.cos (φ x/s) * materialSquareRow ((materialCoframe (I := IM) b hx).equivFun (mvfderiv IM φ x)) h := by
  intro φ
  exact congrArg (fun t => -Real.cos (φ x/s) * t) (originalPrimitiveStress_square (I := IM) b hx (mvfderiv IM φ x) h)

variable (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (ε : ℝ)

local notation "layout₀" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin (D.beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw i x
local notation "recv" => fundedReceiver D.name
local notation "detector" => restoredMasterCode z D.name recv (rowCode code)

/-- Exact expansion of a target-indexed input into the actual site,
registered mode and three Fourier labels of that target. The numerical
code vanishes on the other receiving family in the installed table. -/
private theorem physical_master_entries {J K Site L : Type*} [DecidableEq J] [DecidableEq K] [Fintype K]
    [Fintype Site] [Fintype L] {X : Type*}
    (target : Site → J) (d : Site → X → ℝ) (r : J → K) (w : J → L → ℝ)
    (H : K → L → Fin 3 → ℝ) (i : J) (x : X) (δ : ℝ) :
    (δ * Incidence.siteAmplitude target d i x) * (∑ l, w i l * ∑ k, H (r i) l k) =
      ∑ site ∈ Finset.univ.filter (fun t => target t=i),
        ∑ e : K × L, ∑ k : Fin 3, d site x * (δ * (if r i=e.1 then w i e.2 else 0)) * H e.1 e.2 k := by
  classical
  have amp : Incidence.siteAmplitude target d i x =
      ∑ site ∈ Finset.univ.filter (fun t => target t=i), d site x := by
    simp only [Incidence.siteAmplitude,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro site _
    by_cases h : target site = i <;> simp [h]
  have scale : δ * (∑ site ∈ Finset.univ.filter (fun t => target t=i), d site x) =
      ∑ site ∈ Finset.univ.filter (fun t => target t=i), δ * d site x := by rw [Finset.mul_sum]
  rw [amp,scale,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro site _
  rw [Fintype.sum_prod_type]
  have chose (e : K) :
      (∑ l : L, ∑ k : Fin 3, d site x * (δ * (if r i=e then w i l else 0)) * H e l k) =
        if r i=e then (δ*d site x)*(∑ l, w i l * ∑ k, H (r i) l k) else 0 := by
    by_cases he : r i=e
    · subst e
      simp only [if_pos rfl,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      simp only [ite_true]
      ring
    · simp [he]
  simp only [chose]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- At positive physical scale this is the full original held reading.
It includes the differential of the coupled solved ordinary or pulse
potential and the complete list of signed packet entries. -/
theorem original_held_packet_columns {lo hi : ℝ} (s : {r : ℝ // 0<r}) (x : M) (p : Icc lo hi)
    (i : Fin (D.beforePulse+1)) (Q : Old x) :
    let mark : PaidMark n M lo hi := (x,physicalAngles s x,p)
    let solved (u : M) := solvedScalarFamily layout₀ ds base₀ ε u i
    let A := nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε mark
    let w (e : PublicMode n) := if recv i=e.1 then C.mulVec (detector i) e.2 else 0
    A Q i = (pulseDiagonal (Fin.last D.beforePulse) p.val i) *
      originalSquare (I := IM) x (mvfderiv IM solved x) Q +
      ∑ site ∈ Finset.univ.filter (fun t => upperSiteLabel t=i),
        ∑ e : PublicMode n, ∑ k : Fin 3, d site x * (δ * w e) * packetMasterStress D raw z seed pulse a s x e k Q := by
  intro mark solved A w
  let amp := Incidence.siteAmplitude (upperSiteLabel (p := D.beforePulse+1)
    (d := siteColorBound (oldDegree n))) d i x
  let entries (e : Fin 2) (l : Fin (count n)) (k : Fin 3) := packetMasterStress D raw z seed pulse a s x ⟨e,l⟩ k Q
  let hGroup (e : Fin 2) (l : Fin (count n)) := packetMasterStress_group D raw z seed pulse a s x ⟨e,l⟩ Q
  let H (e : Fin 2) (l : Fin (count n)) := originalPublicHarmonic (I := IM) (id : M → M)
    (fun t g k u => publicAngle (fundedTorusAxis n) z.elementary t g k (physicalAngles s u))
    sourceFields (0,x) e l Q
  have group (e l) : H e l = ∑ k, entries e l k := hGroup e l
  change (pulseDiagonal (Fin.last D.beforePulse) p.val i * originalSquare (I := IM) x (mvfderiv IM solved x) Q +
    (δ*amp) * (∑ l, C.mulVec (detector i) l •
      originalPublicHarmonic (I := IM) (Prod.fst : PaidMark n M lo hi → M)
        (fun e g k u => publicAngle (fundedTorusAxis n) z.elementary e g k u.2.1)
          sourceFields (ε,mark) (recv i) l) Q) = _
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  apply congrArg (fun t => pulseDiagonal (Fin.last D.beforePulse) p.val i * originalSquare (I := IM) x (mvfderiv IM solved x) Q + t)
  change (δ*amp) * (∑ l, C.mulVec (detector i) l * H (recv i) l) = _
  simp only [group]
  have hpe := physical_master_entries upperSiteLabel d recv (fun j => C.mulVec (detector j)) entries i x δ
  refine hpe.trans ?_
  apply Finset.sum_congr rfl
  intro site _
  rw [Fintype.sum_prod_type]
  exact (Fintype.sum_sigma (fun e : PublicMode n => ∑ k : Fin 3, d site x * (δ * w e) * packetMasterStress D raw z seed pulse a s x e k Q)).symm

/-- Pull the complete slow debit back to a native chart before forming
the packet. The target sets and site multiplicities remain part of
the original finite data. -/
def materialChartDebit {O R Ax L Site X : Type*} (H : SlowDebit.FourPartData O R Ax L Site M) (point : X → M) :
    SlowDebit.FourPartData O R Ax L Site X where
  ordinary := H.ordinary
  residual := H.residual
  axes := H.axes
  modes := H.modes
  sites := H.sites
  ordinaryRatio := H.ordinaryRatio
  pulseRatio := H.pulseRatio
  terminalRatio := H.terminalRatio
  masterAmplitude := H.masterAmplitude
  ordinaryWeight i := H.ordinaryWeight i ∘ point
  ordinaryPhase i := H.ordinaryPhase i ∘ point
  pulseAmplitude := H.pulseAmplitude ∘ point
  pulseEnergy := H.pulseEnergy ∘ point
  pulsePhase := H.pulsePhase ∘ point
  residualMask j := H.residualMask j ∘ point
  residualEnergy j := H.residualEnergy j ∘ point
  residualPhase j := H.residualPhase j ∘ point
  cutoff j := H.cutoff j ∘ point
  code := H.code
  primaryU j := H.primaryU j ∘ point
  primaryV j := H.primaryV j ∘ point

theorem material_chart_read (c : M) {y : Model} (hy : y∈(extChartAt IM c).target)
    (φ : M → ℝ) (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ) (v : Model) :
    let e := extChartAt IM c
    let x := e.symm y
    let hx : x∈e.source := e.map_target hy
    fderiv ℝ (φ ∘ e.symm) y v = mvfderiv IM φ x ((chart_tangent_equiv hx).choose.symm v) := by
  intro e x hx
  let T := (chart_tangent_equiv hx).choose
  have he : mvfderiv IM (extChartAt IM c) x (T.symm v) = T (T.symm v) :=
    DFunLike.congr_fun (chart_tangent_equiv hx).choose_spec.symm (T.symm v)
  have tangentRead : mvfderiv IM (extChartAt IM c) x (T.symm v) = v := he.trans (T.apply_symm_apply v)
  rw [Incidence.mvfderiv_eq_chart_first hx (hφ.mdifferentiableAt (by simp)),ContinuousLinearMap.comp_apply,tangentRead]
  rw [show extChartAt IM c x = y from e.right_inv hy]

theorem sum_master_entries {O R Ax L Site : Type*} {Y : Type*} [AddCommMonoid Y]
    (H : SlowDebit.FourPartData O R Ax L Site Model) (g : Ax → Site → L → Fin 3 → Y) :
    (∑ entry : InstalledPacket.MasterEntry H, g entry.1 entry.2.1 entry.2.2.1 entry.2.2.2) =
      ∑ i ∈ H.axes, ∑ site ∈ H.sites i, ∑ l ∈ H.modes, ∑ k, g i site l k := by
  classical
  simp only [InstalledPacket.MasterEntry,Fintype.sum_sigma,Fintype.sum_prod_type]
  calc
    _ = ∑ i : ↥H.axes, ∑ site ∈ H.sites i.val, ∑ l ∈ H.modes, ∑ k, g i.val site l k := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ site : ↥(H.sites i.val), ∑ l ∈ H.modes, ∑ k, g i.val site.val l k := by
          apply Finset.sum_congr rfl
          intro site _
          exact Finset.sum_coe_sort H.modes (fun l => ∑ k, g i.val site.val l k)
        _ = _ := Finset.sum_coe_sort (H.sites i.val) (fun site => ∑ l ∈ H.modes, ∑ k, g i.val site l k)
    _ = _ := Finset.sum_coe_sort H.axes (fun i => ∑ site ∈ H.sites i, ∑ l ∈ H.modes, ∑ k, g i site l k)

theorem primitive_master_provider_smooth (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (e : PublicMode n) (k : Fin 3) :
    ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((Tphys).read ((Tphys).masterRow (e,k))) := by
  rw [packet_three_master_phases]
  have hs (j : Fin 2) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sourceFields e.1 e.2 j) :=
    linearMaterialPotential_smooth _ _ (fun _ => hf _)
  fin_cases k
  · exact hs 0
  · exact hs 1
  · exact (hs 0).add (hs 1)

variable (ordinaryRatio : Fin D.beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
  (weight : Fin D.beforePulse → M → ℝ) (pulseAmp pulseEnergy : M → ℝ)

local notation "fourParts" => nativeSlowDebit D raw z m ρ sf θ d ds ε δ C code ordinaryRatio
  pulseRatio terminalRatio weight pulseAmp pulseEnergy

set_option backward.isDefEq.respectTransparency false in
/-- The actual physical acceleration in the installed packet is the
placed original Fourier residual plus the master part of the original
held row. The subtracted diagonal is precisely the prior ordinary or
pulse contribution, measured separately in the old frame. The equality
holds for every product of original material tangent vectors. -/
theorem installedAcceleration_original_products {N : ℕ} (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (c : M) (center : Model) (s : {r : ℝ // 0<r}) (y v w : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) {lo hi : ℝ} (p : Icc lo hi)
    (place : (r : Model) → Nrm ((extChartAt IM c).symm r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (axis : Fin (D.beforePulse+1) → Model → EuclideanSpace ℝ (Fin N)) :
    let point := (extChartAt IM c).symm
    let r := center+(s:ℝ) • y
    let x := point r
    let hx : x∈(extChartAt IM c).source := (extChartAt IM c).map_target hy
    let tangent := (chart_tangent_equiv hx).choose.symm
    let Q := stressProductProbe (I := IM) x (tangent v) (tangent w)
    let T := selectedPacketTable D raw z seed point (pulse ∘ point) a
    let H := materialChartDebit fourParts point
    let mark : PaidMark n M lo hi := (x,physicalAngles s x,p)
    let L := nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε mark
    let B : OldLine n → FourEnergy →ₗ[ℝ] Nrm x := fun l => (terminalSpray seed point (pulse ∘ point) a l r).toLinearMap
    let R := originalFourierResidual (I := IM) D raw z sf ds x B mark.2.1
    let solved (i : Fin (D.beforePulse+1)) (u : M) := solvedScalarFamily layout₀ ds base₀ ε u i
    installedAcceleration T H place axis center s y v w = place r (R Q) +
      ∑ i, (L Q i - pulseDiagonal (Fin.last D.beforePulse) p.val i *
        originalSquare (I := IM) x (mvfderiv IM (solved i) x) Q) • axis i r := by
  classical
  intro point r x hx tangent Q T H mark L B R solved
  let α (l : OldLine n) := installedOptionalScalar D raw z l
  let φ (e : PublicMode n) (k : Fin 3) := (Tphys).read ((Tphys).masterRow (e,k))
  have oldPhase (l : OldLine n) : T.read (T.residualRow l) = α l ∘ point :=
    funext fun u => nativeFourierTable_old_phase D raw z seed point l u
  have masterPhase (e : PublicMode n) (k : Fin 3) : T.read (T.masterRow (e,k)) = φ e k ∘ point := by
    have hc := packet_three_master_phases D raw z seed point (pulse ∘ point) a e k
    have ho := packet_three_master_phases D raw z seed (id : M → M) pulse a e k
    change _ = ((Tphys).read ((Tphys).masterRow (e,k))) ∘ point
    rw [ho,Function.comp_id]
    exact hc
  have oldRead (l : OldLine n) (u : Model) : fderiv ℝ (T.read (T.residualRow l)) r u =
      terminalCovector D raw z x l (tangent u) := by
    rw [oldPhase]
    exact material_chart_read c hy _ (installedOptionalScalar_smooth D raw z hf l) u
  have masterRead (e : PublicMode n) (k : Fin 3) (u : Model) : fderiv ℝ (T.read (T.masterRow (e,k))) r u =
      mvfderiv IM (φ e k) x (tangent u) := by
    rw [masterPhase]
    exact material_chart_read c hy _ (primitive_master_provider_smooth D raw z seed pulse a hf e k) u
  let weak (l : OldLine n) := (terminalCovector D raw z x l (tangent v) * terminalCovector D raw z x l (tangent w) *
    installedOptionalMask D sf ds l x) • place r (packetResidualWave D raw z seed point (pulse ∘ point) a r s l)
  have weakSum : (∑ l, weak l) = place r (R Q) := by
    have idn := original_residual_packet_product D raw z seed sf ds point (pulse ∘ point) a r s (tangent v) (tangent w)
    have he := congrArg (place r) idn
    simpa only [map_sum,map_smul,weak] using he.symm
  let master (i : Fin (D.beforePulse+1)) (site : RetainedSite n (D.beforePulse+1)) (e : PublicMode n) (k : Fin 3) :=
    d site x * (δ * (if recv i=e.1 then C.mulVec (detector i) e.2 else 0)) *
      packetMasterStress D raw z seed pulse a s x e k Q
  have masterSum (i : Fin (D.beforePulse+1)) :
      (∑ site ∈ Finset.univ.filter (fun t => upperSiteLabel t=i), ∑ e : PublicMode n, ∑ k, master i site e k) =
      L Q i - pulseDiagonal (Fin.last D.beforePulse) p.val i * originalSquare (I := IM) x (mvfderiv IM (solved i) x) Q := by
    have hi := original_held_packet_columns D raw z seed ds pulse a m ρ θ d δ C code ε s x p i Q
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hi.symm))
  unfold installedAcceleration
  apply congrArg₂ (·+·)
  · calc
      _ = ∑ l : ↥H.residual, weak l := by
        apply Finset.sum_congr rfl
        intro l _
        change ((fderiv ℝ (T.read (T.residualRow ↑l)) r) v * (fderiv ℝ (T.read (T.residualRow ↑l)) r) w *
          H.residualMask ↑l r) • place r (packetResidualWave D raw z seed point (pulse ∘ point) a r s ↑l) = weak ↑l
        simp only [oldRead]
        rfl
      _ = ∑ l, weak l := by
        change (∑ l : ↥(Finset.univ : Finset (OldLine n)), weak l.val) = _
        exact Finset.sum_coe_sort Finset.univ weak
      _ = _ := weakSum
  · calc
      _ = ∑ e : InstalledPacket.MasterEntry H, master e.1 e.2.1 e.2.2.1 e.2.2.2 • axis e.1 r := by
        apply Finset.sum_congr rfl
        intro e _
        let i : Fin (D.beforePulse+1) := e.1
        let site : RetainedSite n (D.beforePulse+1) := e.2.1
        let mode : PublicMode n := e.2.2.1
        let k : Fin 3 := e.2.2.2
        apply congrArg (fun t : ℝ => t • axis i r)
        change fderiv ℝ (T.read (T.masterRow (mode,k))) r v * fderiv ℝ (T.read (T.masterRow (mode,k))) r w *
          d site x * Real.cos (T.read (T.masterRow (mode,k)) r / (s:ℝ)) *
          (-(δ*(if recv i=mode.1 then C.mulVec (detector i) mode.2 else 0))) = master i site mode k
        rw [masterRead,masterRead,masterPhase]
        change _ = d site x * (δ*(if recv i=mode.1 then C.mulVec (detector i) mode.2 else 0)) *
          (-Real.cos (φ mode k x/(s:ℝ)) * originalSquare (I := IM) x (mvfderiv IM (φ mode k) x)
            (stressProductProbe (I := IM) x (tangent v) (tangent w)))
        rw [originalSquare_product]
        dsimp only [Function.comp_apply]
        ring
      _ = ∑ i, ∑ site ∈ Finset.univ.filter (fun t => upperSiteLabel t=i),
          ∑ e : PublicMode n, ∑ k, master i site e k • axis i r :=
        sum_master_entries H (fun i site e k => master i site e k • axis i r)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← masterSum]
        simp only [Finset.sum_smul]

/-- Restoring the preceding solved diagonal to the genuine terminal
packet gives the original measured tensor family Γ and the selected
four-harmonic residual in their respective target placements. -/
theorem installedAcceleration_gamma {N : ℕ} (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (c : M) (center : Model) (s : {r : ℝ // 0<r}) (y v w : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) {lo hi : ℝ} (p : Icc lo hi)
    (place : (r : Model) → Nrm ((extChartAt IM c).symm r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (axis : Fin (D.beforePulse+1) → Model → EuclideanSpace ℝ (Fin N)) :
    let point := (extChartAt IM c).symm
    let r := center+(s:ℝ) • y
    let x := point r
    let hx : x∈(extChartAt IM c).source := (extChartAt IM c).map_target hy
    let tangent := (chart_tangent_equiv hx).choose.symm
    let Q := stressProductProbe (I := IM) x (tangent v) (tangent w)
    let T := selectedPacketTable D raw z seed point (pulse ∘ point) a
    let H := materialChartDebit fourParts point
    let mark : PaidMark n M lo hi := (x,physicalAngles s x,p)
    let Γ := nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark
    let B : OldLine n → FourEnergy →ₗ[ℝ] Nrm x := fun l => (terminalSpray seed point (pulse ∘ point) a l r).toLinearMap
    let R := originalFourierResidual (I := IM) D raw z sf ds x B mark.2.1
    let solved (i : Fin (D.beforePulse+1)) (u : M) := solvedScalarFamily layout₀ ds base₀ ε u i
    let diagonal (i : Fin (D.beforePulse+1)) := pulseDiagonal (Fin.last D.beforePulse) p.val i *
      originalSquare (I := IM) x (mvfderiv IM (solved i) x) Q
    installedAcceleration T H place axis center s y v w + (∑ i, diagonal i • axis i r) =
      place r (R Q) + ∑ i, Γ i (tangent v) (tangent w) • axis i r := by
  intro point r x hx tangent Q T H mark Γ B R solved diagonal
  let L := nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε mark
  have h := installedAcceleration_original_products D raw z seed sf ds pulse a m ρ θ d δ C code ε
    ordinaryRatio pulseRatio terminalRatio weight pulseAmp pulseEnergy hf c center s y v w hy p place axis
  have idn : installedAcceleration T H place axis center s y v w =
      place r (R Q) + ∑ i, (L Q i - diagonal i) • axis i r := h
  rw [idn,add_assoc,← Finset.sum_add_distrib]
  apply congrArg (place r (R Q) + ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_smul,sub_add_cancel]
  exact congrArg (fun t : ℝ => t • axis i r)
    (native_original_products D raw hf z m ρ θ d ds δ C code ε mark (tangent v) (tangent w) i)

#print axioms packetWave_eq_energyColumn
#print axioms original_residual_packet_columns
#print axioms original_held_packet_columns
#print axioms installedAcceleration_original_products
#print axioms installedAcceleration_gamma

end CriticalEmbedding.Coefficients.NativeStress

