module

public import Kondo.BeamSkip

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

def Lab.small (r n : ℕ) (δ : ℝ) := z.surcharge r n δ r

theorem Lab.small_nn (hn : 0 < n) (hδ : 0 ≤ δ) (r : ℕ) :
    0 ≤ z.small r n δ := z.surcharge_nn hn hδ r r

theorem Lab.small_le (hδ : 0 ≤ δ) {m : ℕ} (h : m ≤ r) :
    z.surcharge r n δ m ≤ z.small r n δ := by
  unfold small surcharge
  have ha := z.allowance_pos r
  gcongr

theorem Lab.small_limit (r : ℕ) {τ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n => z.small r n (τ n)) atTop (𝓝 0) := by
  simpa only [mul_zero,add_zero] using! (z.estimate_limit r).add
    (((ht.const_mul (z.allowance r)).const_mul (r:ℝ)).const_mul (r:ℝ))

theorem spread_zero {I : Type} [Fintype I] (W : List (I → ℝ)) : spread 0 W = 0 :=
  map_zero (spreadMap W)

theorem Lab.short [Nonempty V] (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4)
    (hen : Even n) (hδ : 0 ≤ δ) (hd : 0 ≤ d) (hy : ∀ x ∈ Y, Light δ d x)
    (he : (-1:ℝ)^Y.length = 1) (hr : Y.length + l.length ≤ r) :
    |spread (z.value l) (Y.map veil)| ≤ z.mass * d^Y.length + z.small r n δ := by
  by_cases hl : (l.map Prod.fst).Nodup
  · have h := z.mixture (U := []) hn hm hen hδ hd hl hy (by simp) (by simpa using he) (r := r) (by simpa using hr)
    simp only [Credit,wallet,List.map_nil,List.nil_append,List.prod_nil,mul_one] at h
    exact h.trans (add_le_add le_rfl (z.small_le hδ (by omega)))
  rw [show z.value l = 0 from funext (z.vanish hl),spread_zero,abs_zero]
  exact add_nonneg (mul_nonneg z.mass_pos.le (pow_nonneg hd _)) (z.small_nn hn hδ r)

end Chrono

end Reduction

end Kondo
