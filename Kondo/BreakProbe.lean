module

public import Kondo.BreakGibbs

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

open Kondo.Gas Kondo.DOS

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ} {w : V → ℝ} {g u h a dt : ℝ}
  {m n : ℕ} {E : Levels (oneBody J)}

theorem multiply (w : V → ℝ) (L : List V) :
    backwards (fun i => 1 + ((0:ℝ)*w i) • atSite i locZ) L = 1 ∧
    HasDerivAt (fun a => backwards (fun i => 1 + (a*w i) • atSite i locZ) L)
      (L.map (fun i => w i • atSite i locZ)).sum 0 := by
  induction L with
  | nil =>
    exact ⟨by simp [backwards],by simpa [backwards] using! hasDerivAt_const (0:ℝ) (1:Op V)⟩
  | cons i L ih =>
    have hd : HasDerivAt (fun a : ℝ => 1 + (a*w i) • atSite i locZ) (w i • atSite i locZ) 0 := by
      simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const (w i)).smul_const
        (atSite i locZ)).const_add (1:Op V)
    refine ⟨by rw [backwards_cons,ih.1];simp,?_⟩
    simp only [List.map_cons,List.sum_cons,backwards_cons]
    have he := ih.2.mul hd
    rw [ih.1,zero_mul,zero_smul,add_zero,one_mul,mul_one,add_comm] at he
    exact he

theorem twist_derivative (w : V → ℝ) : HasDerivAt (twist w) (M w) 0 := by
  have he : ((siteList V).map (fun i => w i • atSite i locZ)).sum = M w := by
    rw [← List.sum_toFinset _ (show (siteList V).Nodup from nodup_toList _)]
    simp [siteList,M]
  rw [← he]
  exact (multiply w _).2

end Impulse

end Reduction

end Kondo
