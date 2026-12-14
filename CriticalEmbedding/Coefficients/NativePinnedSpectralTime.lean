import CriticalEmbedding.Coefficients.NativeOriginalOpenedReserve
import CriticalEmbedding.Coefficients.NativeMaterialSpectralTime

/-! Choose one opening and one spectral hit before extending the two
physical tables to material parameters. Equality of the reference tables
fixes the root and both normalized speeds as time germs. In particular the
same central divisor estimate works for every extension. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Function CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open scoped Classical Topology ContDiff Matrix ComplexOrder Matrix.Norms.Elementwise

universe u

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Columns" => Matrix ι (Fin 2) ℂ
local notation "Table" => ((Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ)

/-- Only the time coordinate varies here. The closed price interval gives
the phase equations on a full time germ at the original material center. -/
private theorem center_time_germ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {plus minus : X × ℝ → ℝ} {good : X × ℝ → Prop} {x : X} {L t R : ℝ} {q : ℚ}
    (w : OriginalMaterialTimeWindow plus minus good x L t R q) :
    ∀ᶠ s in 𝓝 t,good (x,s) := by
  obtain ⟨l,r,_,_,_,_,O,_,_,lt,tr,_,_,_,_,_,_,hx,_,_,all⟩ := w
  filter_upwards [Icc_mem_nhds lt tr] with s hs
  exact ((all x hx).2.2.2.2.1 s hs).1

/-- The price on the exact central divisor is chosen on the original
angular bracket. The smaller material neighborhood and the price on
perturbed grades may depend on the extension of the two physical tables. -/
theorem OriginalOpeningReserve.fixed_material_trace
    {P V : ℝ × ℝ → Table} {β : Fin 2 → Fin 2 → ℝ} {good : ℝ × ℝ → Prop} {α : ℝ}
    (reserve : OriginalOpeningReserve P V β good α) :
    ∃ (p L t R price : ℝ) (q : ℚ) (root₀ : ℝ → ℂ) (H₀ : ℝ → Matrix ι ι ℂ),
      let U₀ (s : ℝ) := rightChartColumns (physicalRightColumns (P (p,s)) β) (root₀ s)
      let Z₀ (s : ℝ) := sqrtWeightedColumns (phaseImaginaryWeight (H₀ s)) (U₀ s)
      let pos₀ (s : ℝ) := spectralPlus (gramCross (Z₀ s)) (gramDet (Z₀ s))
      let neg₀ (s : ℝ) := spectralMinus (gramCross (Z₀ s)) (gramDet (Z₀ s))
      0<p ∧ p<α ∧ 0<L ∧ L<t ∧ t<R ∧ R<α ∧ 0<price ∧
      (∀ s∈Icc L R,good (p,s)) ∧
      (∀ a b : ℕ, price/((a:ℝ)+1)^2 ≤ |((a:ℝ)+1)*pos₀ t+((b:ℝ)+1)*neg₀ t|) ∧
      ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (x : X)
        (A B : X × ℝ → Columns) (valid : X × ℝ → Prop),
        (∀ᶠ y in 𝓝 (x,t),valid y) →
        (∀ᶠ y in 𝓝 (x,t),ContDiffAt ℝ ∞ A y ∧ ContDiffAt ℝ ∞ B y) →
        (∀ᶠ s in 𝓝 t,A (x,s)=physicalRightColumns (P (p,s)) β ∧
          B (x,s)=physicalRightColumns (V (p,s)) β) →
        ∃ (root : X × ℝ → ℂ) (H : X × ℝ → Matrix ι ι ℂ),
          let U (y : X × ℝ) := rightChartColumns (A y) (root y)
          let Z (y : X × ℝ) := sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
          let pos (y : X × ℝ) := spectralPlus (gramCross (Z y)) (gramDet (Z y))
          let neg (y : X × ℝ) := spectralMinus (gramCross (Z y)) (gramDet (Z y))
          OriginalMaterialTimeWindow pos neg
            (fun y => valid y ∧ OriginalMaterialPhaseAt A B root H y) x L t R q ∧
          (∀ᶠ s in 𝓝 t,root (x,s)=root₀ s ∧ twoColumnGram (Z (x,s))=twoColumnGram (Z₀ s) ∧
            pos (x,s)=pos₀ s ∧ neg (x,s)=neg₀ s) ∧
          ∀ a b : ℕ,price/((a:ℝ)+1)^2 ≤ |((a:ℝ)+1)*pos (x,t)+((b:ℝ)+1)*neg (x,t)| := by
  obtain ⟨p,L,t,R,slope,_,_,_,price,q,r₀,M₀,hp,pα,hL,lt,tr,Rα,hslope,_,_,_,hprice,_,_,
    hit,_,_,_,atTime,_,central,_⟩ := reserve
  refine ⟨p,L,t,R,price,q,fun s => r₀ (p,s),fun s => M₀ (p,s),?_⟩
  intro U₀ Z₀ pos₀ neg₀
  refine ⟨hp,pα,hL,lt,tr,Rα,hprice,fun s hs => (atTime s hs).1,fun a b => (central a b).1,?_⟩
  intro X normX spaceX completeX x A B valid here smooth same
  let ratio (s : ℝ) := spectralRatio (gramCross (Z₀ s)) (gramDet (Z₀ s))
  have inTime : ∀ᶠ s in 𝓝 t,s∈Icc L R := Icc_mem_nhds lt tr
  have pin : ContDiff ℝ ∞ (fun s : ℝ => (p,s)) := contDiff_const.prodMk contDiff_id
  obtain ⟨root,H,rootEq,window⟩ :=
    original_phase_material_time_price A B (fun s => r₀ (p,s)) (fun s => M₀ (p,s)) x t valid
      here smooth (by
        filter_upwards [inTime] with s hs
        exact (atTime s hs).2.2.2.1.comp s pin.contDiffAt)
      (atTime t ⟨lt.le,tr.le⟩).2.2.2.2.1 (by
        filter_upwards [same,inTime] with s pair hs
        dsimp only
        rw [pair.1,pair.2]
        obtain ⟨_,_,_,_,_,_,_,compat,_,_,_,_,_,positive,gram,_⟩ := atTime s hs
        exact ⟨compat,positive,gram⟩)
      q lt tr hslope ratio (fun s hs => (atTime s hs).2.1.le) hit (by
        filter_upwards [same] with s pair
        dsimp only
        rw [pair.1] <;> rfl)
  refine ⟨root,H,?_⟩
  intro U Z pos neg
  have agree : ∀ᶠ s in 𝓝 t,root (x,s)=r₀ (p,s) ∧ twoColumnGram (Z (x,s))=twoColumnGram (Z₀ s) ∧
      pos (x,s)=pos₀ s ∧ neg (x,s)=neg₀ s := by
    filter_upwards [same,inTime,rootEq,center_time_germ window] with s pair hs eq atS
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,gram,_⟩ := atS.2
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,oldGram,_⟩ := atTime s hs
    have G : twoColumnGram (Z (x,s))=twoColumnGram (Z₀ s) := by
      calc
        _ = phaseRowGram (rightChartColumns (A (x,s)) (root (x,s)))
            (rightChartColumns (B (x,s)) (root (x,s))) := gram
        _ = _ := by rw [eq,pair.1,pair.2]; exact oldGram.symm
    have cr := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℂ => (C 0 1).im) G
    have dt := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℂ => C.det.re) G
    exact ⟨eq,G,congrArg₂ spectralPlus cr dt,congrArg₂ spectralMinus cr dt⟩
  refine ⟨window,agree,?_⟩
  intro a b
  rw [agree.self_of_nhds.2.2.1,agree.self_of_nhds.2.2.2]
  exact (central a b).1

#print axioms OriginalOpeningReserve.fixed_material_trace

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
