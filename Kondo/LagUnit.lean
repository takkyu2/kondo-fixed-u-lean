module

public import Kondo.LagControl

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

theorem Lab.sample_bounded (x y i : V) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ k : Fin n, |z.sample x y i n k| ≤ a := by
  obtain ⟨a,ha,hh⟩ := z.mark_bounded i
  refine ⟨16*16*a,by positivity,?_⟩
  filter_upwards [hh,eventually_ge_atTop 2] with n hn hd
  intro k
  have he : 0 < n := by omega
  rw [sample,dite_eq_left hd,abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul (z.entry_bound he _ _) (z.entry_bound he _ _)
    (abs_nonneg _) (by norm_num)) (hn k) (abs_nonneg _) (by norm_num)

end Chrono

end Reduction

end Kondo
