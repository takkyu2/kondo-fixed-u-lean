module

public import Kondo.RetreatPull

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas

variable {m n r : ℕ} {dt s t q δ g u T b : ℝ} {E : Levels (oneBody (cubeJ m))}
  {V P Q : GridV m n} {R : GridR m n} {W : GridWeight m n}
  {y : Lab (Cube m)}

theorem Data.first (h : Data y E q δ n) :
    Safe q 1 (2*y.mass) (highPrice 1)
      (unfoldWeight (y.seed n) (start E n (y.dt n) y.T) (identityRow _)
        (start E n (y.dt n) y.T) id) := by
  obtain ⟨P,Q,k,hf⟩ := begin_flow h.detail h.account h.cost h.low h.small h.tiny
  have hm := y.mass_pos
  have p : March (n := n) E (y.dt n) y.T q δ y.g y.u (descend 1)
      (push (identityRow _) Q) (identityRow _) :=
    ⟨hf,fun _ a _ => a _ _ k⟩
  have hh := h.return_all p h.room
  have he := effective_seed (packet_flip (y.dt n) (centered E n (y.dt n) y.T))
    (tick_surface (Cube m) n) (y.dt n) y.g y.u 0 (y.obs n)
  rw [identityRow_unique _ _ (inferInstanceAs (DecidableEq (Place m n)))] at he
  have hs : 16 ≤ q*1 := h.room.trans (mul_le_mul_of_nonneg_left
    (descend_le zero_lt_one) h.account.le)
  apply safe_back he (uv_split E n (y.dt n) y.T (descend 1)) k h.account zero_lt_one
    hs (by positivity) h.empty
  rw [show mult (identityRow (Place m n)) (identityRow _) = identityRow _ by
    funext i j; simp [mult,identityRow]]
  exact hh

theorem Lab.opening {X : Type} [Fintype X] (z : Lab X) (n : ℕ)
    (d : DecidableEq (Strand X n)) :
    unfoldWeight (z.seed n) (z.F n) (@identityRow _ d) (z.F n) id = z.value (n:=n) := by
  have he : Reproduces (z.F n) id (z.F n) := ⟨z.flip,fun _ _ => rfl⟩
  funext l W
  have ht := initial_eq he (ticks _ n) (z.dt n) z.g z.u 0 (z.obs n) l W
  rw [identityRow_unique _ _ d] at ht
  exact ht

theorem Data.initial (h : Data y E q δ n) :
    Safe q 1 (2*y.mass) 512 (y.value (n := n)) := by
  have hx := h.first
  have hf := h.modes n h.detail.npos
  rw [← hf,show highPrice 1 = 256 by simp [highPrice,amp]] at hx
  rw [y.opening] at hx
  have hm := y.mass_pos
  exact hx.relax h.account zero_lt_one (by positivity) (by norm_num) (by norm_num)

end Chrono

end Reduction

end Kondo
