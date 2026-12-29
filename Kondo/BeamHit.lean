module

public import Kondo.BeamGather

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

theorem Lab.collect (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4) (hδ : 0 ≤ δ)
    (hd : 0 ≤ d) (hx : Light δ d x) (hy : ∀ x ∈ Y, Light δ d x)
    (hr : U.length + (x::Y).length ≤ r) (l : Pick V n)
    (hh : ∀ k ∉ instruments U, z.Credit l (U++[singleTime x k]) Y δ d r) :
    z.Credit l U (x::Y) δ d r := by
  have hc : (instruments U).card ≤ r := (List.toFinset_card_le _).trans
    (by rw [List.length_map]; omega)
  have hu := product_nn volume_nn U
  have ht := product_nn rent_nn U
  have h₁ := z.mass_pos
  have h₂ := z.allowance_pos r
  have h₃ := z.surcharge_nn hn hδ r Y.length
  have hs := sum_hits (a := z.mass * (U.map volume).prod * d^Y.length)
    (b := z.surcharge r n δ Y.length * (U.map rent).prod)
    (c := z.allowance r * (U.map rent).prod)
    (H := fun k => z.wallet l (U++[singleTime x k]) Y) hδ hx hc
    (by positivity) (by positivity) (by positivity) (fun k _ => z.hit hn hm l hy hr k) (by
      intro k hk
      have he := hh k hk
      simp only [Credit,wallet,List.map_append,List.map_singleton,List.prod_append,
        List.prod_singleton] at he
      unfold wallet
      simp only [List.map_append,List.map_singleton]
      exact he.trans_eq (by ring))
  unfold Credit wallet
  rw [veil_sum]
  refine hs.trans_eq ?_
  rw [List.length_cons,pow_succ]
  unfold surcharge
  push_cast
  ring

end Chrono

end Reduction

end Kondo
