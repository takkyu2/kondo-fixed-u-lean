module

public import Kondo.BraggInfrared

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

open Kondo.Flow

def recover (g u a X Y : ℝ) := 8/(a*g)*(Y-X+a*u/4*X)

theorem spin_recovery {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
    {η : V → ℝ} (hw : State (gibbs (H o J g u) T false))
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hz : ∀ i, J i i = 0)
    (hc : ∀ i, ∑ j, |J i j| ≤ 6) (hs : ∀ i, η i*η i=1)
    (hg : 0 < g) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    (ha : 0 < a) (hl : a ≤ 1/1024) (i j : V) :
    |η i * zz (gibbs (H o J g u) T false) i j -
      recover g u a (reading o J η g u T a j i) (reading o J η g u T (2*a) j i)| ≤
    7000*a/g := by
  have ht := (slab_recovery o J g u a 6 13 ho hj hz (by norm_num) hc hg hu
    (by linarith only [hb]) ha (by linarith only [hl]) i).2.2
  have he := (ht.mul (cap_z j)).mean hw
  have hf : |η i| = 1 := by
    nlinarith only [sq_abs (η i),sq (η i),hs i,abs_nonneg (η i)]
  let ω := gibbs (H o J g u) T false
  let X := shortSpin (H o J g u) o g u a i
  have hy : η i * zz ω i j -
      recover g u a (reading o J η g u T a j i) (reading o J η g u T (2*a) j i) =
      -(η i * ω ((X-atSite i locZ)*atSite j locZ)) := by
    simp only [X,ω,shortSpin,zz,reading,recover,Nat.cast_ofNat,sub_mul,add_mul,
      smul_mul_assoc,map_smul,smul_eq_mul,map_sub,map_add]
    ring
  rw [hy,abs_neg,abs_mul,hf,one_mul]
  apply he.trans
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hg]
  linarith only [mul_le_mul_of_nonneg_left hb ha.le,mul_pos ha hg,ha]

end Bragg

end Kondo
