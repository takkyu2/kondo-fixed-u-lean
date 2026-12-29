module

public import Kondo.BeamAll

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

open Kondo.Gas Kondo.Gas.Hub

variable {V : Type} [Fintype V] {o : V → ℕ} {n : ℕ} {k : Fin n}
  {l : Pick V n} {M : Set (Fin n)} {s : Finset (Fin n)} {L : List (Fin n)}
  {p w : Fin n → V → ℝ} {q : Fin n → Bool × Bool} {v : V → ℝ} {a b : ℝ}

variable {U : List (Beam V n)} {r : ℕ} (z : Lab V)

variable {δ d : ℝ} {x : Fog V n} {Y : List (Fog V n)}

def pulse (i : Strand V n) : Beam V n := (i.2.1.1,(i.1,i.2.2),atom i.2.1.2)

@[simp] theorem pulse_enc (i : Strand V n) : enc (pulse i) = atom i :=
  ray_atom i.2.1.1 (i.1,i.2.2) i.2.1.2

@[simp] theorem pulse_rent (i : Strand V n) : rent (pulse i) = 1 := tax_atom _

@[simp] theorem pulse_volume (i : Strand V n) : volume (pulse i) = 1 := by
  simp [volume,pulse,atom,size]

theorem Lab.short_pair [Nonempty V] (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4)
    (hen : Even n) (hδ : 0 ≤ δ) (hd : 0 ≤ d) (hx : Light δ d x)
    (i : Strand V n) (hr : 2 + l.length ≤ r) :
    |∑ j, veil x j * z.value l [i,j]| ≤ z.mass * d + z.small r n δ := by
  by_cases hl : (l.map Prod.fst).Nodup
  · have h := z.mixture (U := [pulse i]) (Y := [x]) hn hm hen hδ hd hl
      (by simpa using hx) (by simp) (by norm_num) (r := r) hr
    simp only [Credit,wallet,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      pulse_enc,spread_atom,List.prod_cons,List.prod_nil,pulse_volume,pulse_rent,mul_one,
      List.length_cons,List.length_nil,Nat.zero_add,pow_one] at h
    rw [spread_cons] at h
    exact h.trans (add_le_add le_rfl (z.small_le hδ (by omega)))
  simp only [z.vanish hl,mul_zero,sum_const_zero,abs_zero]
  exact add_nonneg (mul_nonneg z.mass_pos.le hd) (z.small_nn hn hδ r)

end Chrono

end Reduction

end Kondo
