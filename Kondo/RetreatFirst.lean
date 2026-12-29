module

public import Kondo.RetreatLift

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

theorem Setup.supply (h : Setup y E q δ) (hm : gibbs y.core y.T false y.S = 0) :
    ∀ᶠ n in atTop, Even n → Data y E q δ n := by
  have hq := h.account
  have hh := y.no_limit.abs
  rw [hm,mul_zero,abs_zero] at hh
  have hp : 0 < 2*y.mass * ratio q 1 := mul_pos
    (mul_pos (by norm_num) y.mass_pos) (ratio_pos hq zero_lt_one)
  obtain ⟨r,hr⟩ := y.plenty (t := 16/q) (by positivity)
  filter_upwards [hr,detailed_grid E y.temp,hh.eventually (gt_mem_nhds hp)] with n hn hd hz
  intro he
  refine ⟨h,hd,he,⟨r,hn⟩,?_⟩
  rw [← h.modes n hd.npos,Lab.seed,seed_pf]
  exact le_of_lt hz

theorem Setup.tokens (h : Setup y E q δ) (hm : gibbs y.core y.T false y.S = 0) :
    ∀ᶠ n in atTop, Data y E q δ (2*n) := by
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    apply tendsto_atTop_mono (f := id) (by intro n; change n ≤ _;omega) tendsto_id
  filter_upwards [h2.eventually (h.supply hm)] with n hn
  exact hn (even_two_mul n)

end Chrono

end Reduction

end Kondo
