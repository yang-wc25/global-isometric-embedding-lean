import CriticalEmbedding.Feedback.InstalledColumn

/-! Move the three scalar caps to the common prepaid band bounds.
Every visit, coefficient, price witness and installed pair is retained. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {n stage : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,E n) M] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {ι₀ κ : Type*} [Fintype ι₀] [DecidableEq ι₀] [DecidableEq κ]
  {par : PhysicalFeedbackParameters n stage} {J order : ℕ}
  {radius C L α price radius' C' price' : ℝ}
  {site : MixedPhysicalSite κ ι₀ n M} {w : {s : ℝ // 0 < s}} {i : ι₀}
  {W T : QuarticWeight n M} {j : Fin W.count} {l : Fin T.count} {D₀ : Set M}

universe uVisit

theorem SolvedColumn.mono
    (plan : SolvedColumn.{_,_,_,uVisit} (W:=W) (T:=T) S par J order radius C L α price site w i j l D₀)
    (hr : radius ≤ radius') (hc : C ≤ C') (hp : price ≤ price') :
    SolvedColumn.{_,_,_,uVisit} (W:=W) (T:=T) S par J order radius' C' L α price' site w i j l D₀ := by
  rcases plan with ⟨k,ℓ,I,ft,rest⟩
  letI : Fintype I := ft
  rcases rest with ⟨z,N,Z,O,rowCost,inverseCost,B,inside,convex,hz,op,incl,dom,seen,
    region,purchase,one,lift,curvature,reserve,rest⟩
  rcases rest with ⟨m,β,damping,ρ₁,moments,count,pd,freq,norms,form,rp,rs,high,decays,
    magnitude,left,right,coord,weight,mesh,χ,U,V,rest⟩
  rcases rest with ⟨fit,mask,seller,smooth,plateau,center,fullReal,fullImag,oldReal,oldImag,
    fee,solution,initial,nf,ns,start,allowed,cap,rest⟩
  have wider := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hr (Real.rpow_nonneg site.positive.le par.β)) w.property.le
  refine ⟨k,ℓ,I,ft,z,N,Z,O,rowCost,inverseCost,B,inside,convex,hz,op,incl,dom,seen,
    fun x hx => (region x hx).trans wider,purchase,one,lift,curvature,reserve,
    m,β,damping,ρ₁,moments,count,pd,freq,norms,form,rp,rs,high,decays,
    magnitude,left,right,coord,weight,mesh,χ,U,V,fit,mask,seller,smooth,plateau,
    center,fullReal,fullImag,oldReal,oldImag,fee,solution,initial,nf,ns,start,
    allowed.trans hc,cap.trans hp,rest⟩

#print axioms SolvedColumn.mono
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
