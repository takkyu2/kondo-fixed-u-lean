module

public import Kondo.CapeMass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

open Kondo.Readout Kondo.OrderingField

variable {V : Type} [Fintype V] {A : Op V} {ω : Op V →ₗ[ℝ] ℝ} {f w : V → ℝ}
  {x y h a b t r g u T : ℝ} {m : ℕ}

open Kondo.Gas

theorem factor_list (f : V → ℝ) (ht : 0 < t) (L : List V) :
    ∃ c : ℝ, 0 < c ∧
      diagonal (fun z => Real.exp (t*(L.map (fun i => f i*spinVal i z)).sum)) =
        c • backwards (fun i => 1 + (t*tilt t f i) • atSite i locZ) L := by
  induction L with
  | nil => exact ⟨1,one_pos,by simp [backwards]⟩
  | cons i L ih =>
    obtain ⟨c,hc,hL⟩ := ih
    refine ⟨c*center (t*f i),by unfold center;positivity,?_⟩
    rw [backwards_cons,← smul_smul,← mul_smul_comm,← smul_mul_assoc,
      ← hL,← factor ht f i,diagonal_mul_diagonal]
    congr 1
    funext z
    simp only [List.map_cons,List.sum_cons,← Real.exp_add]
    ring_nf

def weight (f : V → ℝ) (t : ℝ) : Op V := diagonal (fun z => Real.exp (t*Readout.value f z))

theorem factor_weight (ht : 0 < t) (f : V → ℝ) :
    ∃ c : ℝ, 0 < c ∧ weight f t = c • twist (tilt t f) t := by
  have he (z : Kondo.Config V) :
      ((siteList V).map (fun i => f i*spinVal i z)).sum = Readout.value f z := by
    rw [← List.sum_toFinset _ (show (siteList V).Nodup from nodup_toList _)]
    simp [siteList,Readout.value]
  simpa only [he,weight,twist] using factor_list f ht (siteList V)

end Impulse

end Reduction

end Kondo
