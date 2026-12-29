module

public import Kondo.LagInsert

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

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u s t dt : ℝ} {j i : V}
  {m n : ℕ} {k : Fin n} (L : Levels A)

variable {E : Levels (oneBody J)} (z : Lab V) {x y : V} {l : Fin n}

theorem Lab.profile (x y i : V) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k : Fin n, 2 ≤ k.val →
      |z.sample x y i n k - z.form x y i (stampTime (z.dt n) k,0,0)| ≤ ε := by
  obtain ⟨d,hd,hh⟩ := tube (z.form_cont x y i) (1/z.T) he
  filter_upwards [eventually_gt_atTop 0,z.mild (show (1:ℝ) ≤ 4 by norm_num),
    z.limit.eventually (gt_mem_nhds hd),
    (z.estimate_limit 1).eventually (gt_mem_nhds hd)] with n hn hm ha hb
  intro k hk
  rw [z.moved x y i hk]
  exact hh _ ⟨stamp_nn (z.pos hn) k,(stamp_lt (z.pos hn) (step_exact z.T hn) k).le⟩ _ _
    (by rw [abs_of_pos (z.pos hn)];exact ha)
    ((z.mark_error hn hm k i).trans_lt hb)

end Chrono

end Reduction

end Kondo
