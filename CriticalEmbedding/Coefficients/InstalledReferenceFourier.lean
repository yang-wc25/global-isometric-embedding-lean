import CriticalEmbedding.Coefficients.InstalledMixedAngularRank
import CriticalEmbedding.Stress.ReferenceNormalSprayFourierEnergy

/-! The terminal four-part mean on the original measuring solution. All
six Fourier fields are specified: the slow material map, the integer
rows and both acceleration pairs on the prescribed reference normal.
The same code and same site switches supply the paid master rows. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Matrix Bundle Manifold GlobalEmbedding.Paper Function Stress Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [CompactSpace M] {pos : 0<n}
  {f : M → ReferenceAmbient n}

local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := Iₘ) f

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

def pairCos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : FourEnergy →L[ℝ] V) (k : Fin 2) : V :=
  (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) • B (EuclideanSpace.single (![0,2] k) 1)

def pairSin {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : FourEnergy →L[ℝ] V) (k : Fin 2) : V :=
  (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) • B (EuclideanSpace.single (![1,3] k) 1)

theorem true_pair_energy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : FourEnergy →L[ℝ] V) :
    (1/2 : ℝ)*(∑ k : Fin 2, (‖pairCos B k‖^2+‖pairSin B k‖^2)/(TerminalFourierData.harmonicOrder k : ℝ)^2) =
      ∑ j : Fin 4, ‖B (EuclideanSpace.single j 1)‖^2 := by
  norm_num [pairCos,pairSin,Fin.sum_univ_succ,TerminalFourierData.harmonicOrder,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] <;> ring

private theorem dot_extend {P Q : Type*} [Fintype P] [Fintype Q] (e : P ↪ Q) (a : P → ℤ) (v : Q → ℝ) :
    dotProduct (fun j => ((extendRegister (S := ℤ) e a j : ℤ) : ℝ)) v = ∑ i, (a i : ℝ)*v (e i) := by
  classical
  unfold dotProduct
  let g (j : Q) := ((extendRegister (S := ℤ) e a j : ℤ) : ℝ)*v j
  change (∑ j,g j)=_
  calc
    _ = ∑ j ∈ Finset.univ.map e,g j := (Finset.sum_subset (Finset.subset_univ _) (by
      intro j _ hj
      have h : ¬∃ i, e i=j := by
        rintro ⟨i,rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      simp [g,extendRegister,Function.partialInv,h])).symm
    _ = _ := by simp [g,extendRegister_apply]

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)

def nativeFourierTable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) {X : Type*} (point : X → M) :
    TerminalFourierData (Register n) (OldLabel n) (PublicMode n) X
      (fun x => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (point x)) where
  slow x := masterSlowMap (fundedTorusAxis n) raw (point x)
  primaryU l := extendRegister (register l.1) (fun j => z.elementary l.1 (firstPublic l,j))
  primaryV l := extendRegister (register l.1) (fun j => z.elementary l.1 (secondPublic l,j))
  residualRow := z.oldRows
  cosAccel _ x := pairCos (seed.normalColumn (point x))
  sinAccel _ x := pairSin (seed.normalColumn (point x))

theorem nativeFourierTable_old_phase {X : Type*} (point : X → M) (l : OldLine n) (x : X) :
    let T := nativeFourierTable D raw z seed point
    T.read (T.residualRow l) x = installedOptionalScalar D raw z l (point x) :=
  (oldScalar_eq_integer_read (fundedTorusAxis n) z raw l (point x)).symm

theorem nativeFourierTable_public_phase {X : Type*} (point : X → M) (l : PublicMode n) (i : Fin 2) (x : X) :
    let T := nativeFourierTable D raw z seed point
    T.read (![T.primaryU l,T.primaryV l] i) x = publicScalar (fundedTorusAxis n) z raw l.1 l.2 i (point x) := by
  intro T
  have hr (j : MasterRegister n) : masterSlowMap (fundedTorusAxis n) raw (point x) (register l.1 j) =
      raw (.inl (basicInput n (Fin D.ordinaryCount) (RemainingRegister n) l.1 j)) (point x) := by
    rw [← fundedTorusAxis_public]
    rcases l with ⟨a,k⟩
    fin_cases a <;> simp [masterSlowMap,basicInput]
  fin_cases i <;>
    change dotProduct (fun j => ((extendRegister (S := ℤ) _ _ j : ℤ) : ℝ))
      (masterSlowMap (fundedTorusAxis n) raw (point x)) = _ <;>
    rw [dot_extend,publicScalar_eq] <;> simp only [hr,firstPublic,secondPublic] <;> rfl

/-- Only the earlier pulse energy and slow amplitudes of the installation
enter as adjustable scalar inputs. Held phases are the solved fields,
with the actual final slot reserved for the pulse. -/
def nativeSlowDebit (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (ordinaryRatio : Fin D.beforePulse → ℝ)
    (pulseRatio terminalRatio : ℝ) (weight : Fin D.beforePulse → M → ℝ) (pulseAmp pulseEnergy : M → ℝ) :
    SlowDebit.FourPartData (Fin D.beforePulse) (OldLabel n) (Fin (D.beforePulse+1)) (PublicMode n)
        (RetainedSite n (D.beforePulse+1)) M :=
  let axis := fundedTorusAxis n
  let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base := fun x i => restoredScalarList pos axis z m D.name ρ θ raw i x
  let F := solvedScalarFamily A ds base ε
  { ordinary := Finset.univ, residual := Finset.univ, axes := Finset.univ, modes := Finset.univ
    sites := fun i => Finset.univ.filter fun s => upperSiteLabel s=i
    ordinaryRatio := ordinaryRatio, pulseRatio := pulseRatio, terminalRatio := terminalRatio, masterAmplitude := δ
    ordinaryWeight := weight, ordinaryPhase := fun i x => F x i.castSucc
    pulseAmplitude := pulseAmp, pulseEnergy := pulseEnergy, pulsePhase := fun x => F x (Fin.last D.beforePulse)
    residualMask := installedOptionalMask D sf ds, residualEnergy := fun _ _ => 1
    residualPhase := installedOptionalScalar D raw z
    cutoff := d, code := fun i l => if fundedReceiver D.name i=l.1 then
      (C.mulVec (restoredMasterCode z D.name (fundedReceiver D.name) (rowCode code) i)) l.2 else 0
    primaryU := fun l => publicScalar axis z raw l.1 l.2 0
    primaryV := fun l => publicScalar axis z raw l.1 l.2 1 }

theorem nativeSlowDebit_closed (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (ordinaryRatio : Fin D.beforePulse → ℝ)
    (pulseRatio terminalRatio : ℝ) (weight : Fin D.beforePulse → M → ℝ) (pulseAmp pulseEnergy : M → ℝ) :
    let T := nativeFourierTable D raw z seed (id : M → M)
    let H : SlowDebit.FourPartData (Fin D.beforePulse) (OldLabel n) (Fin (D.beforePulse+1))
        (PublicMode n) (RetainedSite n (D.beforePulse+1)) M :=
      nativeSlowDebit (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
        D raw z m ρ sf θ d ds ε δ C ordinaryRatio pulseRatio terminalRatio weight pulseAmp pulseEnergy
    T.install H = H := by
  intro T H
  have hU : (fun l => T.read (T.primaryU l))=H.primaryU := by
    funext l x
    exact nativeFourierTable_public_phase D raw z seed id l 0 x
  have hV : (fun l => T.read (T.primaryV l))=H.primaryV := by
    funext l x
    exact nativeFourierTable_public_phase D raw z seed id l 1 x
  have hO : (fun l => T.read (T.residualRow l))=H.residualPhase := by
    funext l x
    exact nativeFourierTable_old_phase D raw z seed id l x
  have he : (fun l x => (1/2:ℝ)*∑ k : Fin 2, (‖T.cosAccel l x k‖^2+‖T.sinAccel l x k‖^2)/
      (TerminalFourierData.harmonicOrder k : ℝ)^2)=H.residualEnergy := by
    funext l x
    exact (true_pair_energy (seed.normalColumn x)).trans (seed.energy x)
  rw [TerminalFourierData.install,hU,hV,hO,he]

/-- Read the global reference-normal sphere family at the nominated
slice of the preceding pulse. The raw parameter is shared with the
angular and mixed Jacobians. -/
def terminalSpray {X Pulse : Type*} (point : X → M) (pulse : X → Pulse)
    (a : NormalCoefficientParameters n) (j : OldLine n) (x : X) : FourEnergy →L[ℝ] Nrm (point x) :=
  let Ω := referenceNormalSprayGlobalFamily (I := Iₘ) f (Prod.fst : M × Pulse → M)
    (fun (_ : OldLine n) _ => 1) (fun _ _ => 1) (fun _ y => seed.columns y.1)
  (Ω a (point x,pulse x) j).codRestrict (Nrm (point x)) (fun u => seed.deformed_normal a j (point x) u)

theorem terminalSpray_same_parameter {X Pulse : Type*} (point : X → M) (pulse : X → Pulse)
    (a : NormalCoefficientParameters n) (j : OldLine n) (x : X) (u : FourEnergy) :
    ((terminalSpray seed point pulse a j x u : Nrm (point x)) : ReferenceAmbient n) =
      seed.deformed a j (point x) u := rfl

theorem nativeFourierTable.preserves_slice_energy {X Pulse : Type*} (point : X → M) (pulse : X → Pulse)
    (a : NormalCoefficientParameters n) :
    (nativeFourierTable D raw z seed point).PreservesEnergy
      (fun j x => pairCos (terminalSpray seed point pulse a j x))
      (fun j x => pairSin (terminalSpray seed point pulse a j x)) := by
  let A (_ : OldLine n) (y : M × Pulse) := seed.columns y.1
  let R (_ : OldLine n) (_ : M × Pulse) : ℝ := 1
  let Ω := referenceNormalSprayGlobalFamily (I := Iₘ) f (Prod.fst : M × Pulse → M) R R A
  have hΩ (v : NormalCoefficientParameters n) (y : M × Pulse) (i : OldLine n) (u : FourEnergy) :
      Ω v y i u ∈ Nrm y.1 := seed.deformed_normal v i y.1 u
  have energy (i : OldLine n) (x : X) : (∑ k : Fin 4, ‖A i (point x,pulse x) (EuclideanSpace.single k 1)‖^2)
      = R i (point x,pulse x)^2 := by
    simpa only [A,R,one_pow,seedColumnEnergy,columnEnergy] using seed.energy (point x)
  have paid (i : OldLine n) (x : X) : (1/2:ℝ)*(∑ k : Fin 2,
      (‖(nativeFourierTable D raw z seed point).cosAccel i x k‖^2+‖(nativeFourierTable D raw z seed point).sinAccel i x k‖^2)/
        (TerminalFourierData.harmonicOrder k:ℝ)^2) = R i (point x,pulse x)^2 :=
    (true_pair_energy (seed.normalColumn (point x))).trans (energy i x)
  exact referenceNormalSprayGlobalFamily_terminalSlice_preservesEnergy (I := Iₘ) f point pulse
    (nativeFourierTable D raw z seed point) R R A (fun _ _ => zero_lt_one) energy paid hΩ a

theorem NativeFourierCandidate.reference_fourier_mean (Cdrop : ℕ) (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric Iₘ ∞ (CriticalEmbedding.E n) (TangentSpace Iₘ : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (m : MasterChoices n) (cand : NativeFourierCandidate (n := n) (M := M) (I := 𝓘(ℝ,CriticalEmbedding.E n))
      (pos := pos) (Nmin := Nmin) (code := code) D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C z m)
    (ε δ : ℝ) (ordinaryRatio : Fin D.beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
    (weight : Fin D.beforePulse → M → ℝ) (pulseAmp pulseEnergy : M → ℝ) :
    let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
    let T := nativeFourierTable D raw z seed (id : M → M)
    let H : SlowDebit.FourPartData (Fin D.beforePulse) (OldLabel n) (Fin (D.beforePulse+1))
        (PublicMode n) (RetainedSite n (D.beforePulse+1)) M :=
      nativeSlowDebit (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
        D raw z m ρ sf θ d ds ε δ C ordinaryRatio pulseRatio terminalRatio weight pulseAmp pulseEnergy
    T.RowSeparation H ∧ T.install H = H ∧
    ∀ (a : NormalCoefficientParameters n) (pulse : M → Icc lo hi),
      let P := terminalSpray seed id pulse a
      let T' := {T with cosAccel := fun j x => pairCos (P j x), sinAccel := fun j x => pairSin (P j x)}
      T'.install H=H ∧ ∀ «λ₀» x (v w : TangentSpace Iₘ x), H.family «λ₀» x v w = T'.meanValue H «λ₀» x v w := by
  intro raw T H
  have sep : T.RowSeparation H :=
    NativeFourierCandidate.rowSeparation D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code z m cand T H
  have same := nativeSlowDebit_closed D raw z seed m ρ sf θ d ds ε δ C code ordinaryRatio pulseRatio terminalRatio weight
    pulseAmp pulseEnergy
  refine ⟨sep,same,?_⟩
  intro a pulse P T'
  have pay := nativeFourierTable.preserves_slice_energy D raw z seed id pulse a
  have same' : T'.install H=H := (T.install_eq_of_preserved_energy H _ _ pay).trans same
  have sep' : T'.RowSeparation H := ⟨sep.master,sep.masterOpp,sep.residual,sep.residualOpp⟩
  refine ⟨same',?_⟩
  intro «λ₀» x v w
  rw [← T'.family_apply_eq_meanValue H sep',same']

#print axioms nativeFourierTable.preserves_slice_energy
#print axioms NativeFourierCandidate.reference_fourier_mean

end CriticalEmbedding.Coefficients.FlagStarRows

