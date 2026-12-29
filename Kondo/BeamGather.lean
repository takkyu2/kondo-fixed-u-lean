module

public import Kondo.BeamFees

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

def Lab.surcharge (r n : ℕ) (δ : ℝ) (m : ℕ) :=
  z.estimate r n + m*(r*(z.allowance r*δ))

theorem Lab.surcharge_nn (hn : 0 < n) (hd : 0 ≤ δ) (r m : ℕ) :
    0 ≤ z.surcharge r n δ m := by
  have ha := z.estimate_nn hn r
  have hb := z.allowance_pos r
  unfold surcharge
  positivity

def Lab.wallet (l : Pick V n) (U : List (Beam V n)) (Y : List (Fog V n)) :=
  spread (z.value l) (U.map enc ++ Y.map veil)

def Lab.Credit (l : Pick V n) (U : List (Beam V n)) (Y : List (Fog V n))
    (δ d : ℝ) (r : ℕ) :=
  |z.wallet l U Y| ≤ z.mass * (U.map volume).prod * d^Y.length +
    z.surcharge r n δ Y.length * (U.map rent).prod

theorem Lab.hit (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4) (l : Pick V n)
    (hy : ∀ x ∈ Y, Light δ d x) (hr : U.length + (x::Y).length ≤ r) (k : Fin n) :
    |z.wallet l (U++[singleTime x k]) Y| ≤
      z.allowance r * (U.map rent).prod * rent (singleTime x k) := by
  have hh := z.cap_cost (U := U++[singleTime x k]) hn hm l hy (r := r)
    (by simp at hr ⊢;omega)
  simpa only [wallet,List.map_append,List.prod_append,List.map_singleton,
    List.prod_singleton,mul_assoc] using! hh

end Chrono

end Reduction

end Kondo
