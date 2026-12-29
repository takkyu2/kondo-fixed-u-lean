module

public import Kondo.BeamHit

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

theorem Lab.mixture [Nonempty V] (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4)
    (hen : Even n) (hδ : 0 ≤ δ) (hd : 0 ≤ d) (hl : (l.map Prod.fst).Nodup)
    (hy : ∀ x ∈ Y, Light δ d x) (hu : (U.map Prod.fst).Nodup)
    (he : (-1:ℝ)^(U.length + Y.length) = 1)
    (hr : U.length + Y.length + l.length ≤ r) : z.Credit l U Y δ d r := by
  induction Y generalizing U with
  | nil =>
    simp only [Credit,wallet,List.map_nil,List.append_nil,List.length_nil,pow_zero,mul_one,
      surcharge,Nat.cast_zero,zero_mul,add_zero] at he hr ⊢
    exact z.list_sharp hn hm hen he hu hl hr
  | cons x Y ih =>
    rw [List.forall_mem_cons] at hy
    apply z.collect hn hm hδ hd hy.1 hy.2 (by omega)
    intro k hk
    have ha : ((U++[singleTime x k]).map Prod.fst).Nodup := by
      rw [List.map_append,List.map_singleton,List.nodup_append]
      refine ⟨hu,by simp,?_⟩
      intro i hi j hj
      rw [List.mem_singleton] at hj
      subst j
      exact fun h => hk (List.mem_toFinset.mpr ((show i = k from h) ▸ hi))
    apply ih hy.2 ha
    · rw [List.length_append,List.length_singleton,Nat.add_right_comm]
      simpa only [List.length_cons,← add_assoc] using he
    simp at hr ⊢
    omega

end Chrono

end Reduction

end Kondo
