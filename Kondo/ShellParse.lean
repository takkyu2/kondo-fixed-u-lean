module

public import Kondo.ShellRate
public import Kondo.ShellWeight
public import Kondo.MeshParse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Kondo.DOS

variable {m n : ℕ} {dt T s t r e a x : ℝ} {E : Levels (oneBody (cubeJ m))}

theorem layer_bound {I : Type} [Fintype I] (E : Levels (oneBody (cubeJ m)))
    (F : Cube m → Matrix I I ℝ) (hs : 0 < s) (hr : 0 ≤ r)
    (h : ∀ k, Rows (F k) (r*layer s (E.e k))) :
    Rows (modal E F) (6*s*r) := by
  rintro ⟨i,x⟩
  rw [parseval]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (layer_row E x hs) hr)
  rw [Finset.sum_mul]
  exact sum_le_sum fun k _ =>
    (mul_le_mul_of_nonneg_left (h k i) (sq_nonneg _)).trans_eq (by ring)

theorem layer_cut (E : Levels (oneBody (cubeJ m))) (n : ℕ) (hd : 0 < dt) (hs : 0 < s) :
    let P := cut (omega m n dt) s
    Rows (P*P) (36*dt*s^4) := by
  have hh := layer_bound E (fun k => smooth n dt s (E.e k)*smooth n dt s (E.e k))
    hs (show 0 ≤ 6*dt*s^3 by positivity) fun k => layer_smooth n hd hs (no_zero E k)
  dsimp only
  rw [cut_eq E n dt hs,modal_mul,show 36*dt*s^4 = 6*s*(6*dt*s^3) by ring]
  exact hh

variable [NeZero n]

theorem layer_low (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (hs : 0 < s) (h : ∀ k, Near dt (E.e k)) :
    let L := low (omega m n dt) (actual E n dt T) s
    Rows L (24*dt*s^2) ∧ Rows Lᵀ (24*dt*s^2) := by
  have hh (k : Cube m) := layer_filtered ht hd hn hs (no_zero E k) (h k)
  dsimp only
  rw [low,filtered_eq E n dt T hs,cut_eq E n dt hs,modal_mul,modal_trans,
    show 24*dt*s^2 = 6*s*(4*dt*s) by ring]
  exact ⟨layer_bound E _ hs (by positivity) fun k => (hh k).1,
    layer_bound E _ hs (by positivity) fun k => (hh k).2⟩

theorem layer_pinned (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (hs : 0 < s) (h : ∀ k, Near dt (E.e k)) (i : Fin n) (x y : Cube m) :
    let L := low (omega m n dt) (actual E n dt T) s
    (∑ j, |L (i,x) (j,y)|) ≤ 16*s ∧ (∑ j, |L (j,y) (i,x)|) ≤ 16*s := by
  let F := fun k => smooth n dt s (E.e k)*filtered n dt T s (E.e k)
  have hu (k) : schur (F k) ≤ 4*s*weight (E.e k) := by
    have he := no_zero E k
    have hv := schur_prod (smooth_schur n dt (E.e k) hs) (line_norm ht hd hn he (h k))
    exact (schur_prod (smooth_le n dt (E.e k) hs) (hv.trans
      (layer_pin hs he))).trans_eq (by ring)
  dsimp only
  rw [low,filtered_eq E n dt T hs,cut_eq E n dt hs,modal_mul,
    show 16*s = 4*(4*s) by ring]
  constructor
  · exact pin_bound E F (by positivity) hu i x y
  have hv (k) : schur (F k)ᵀ ≤ 4*s*weight (E.e k) := by rw [schur_sym];exact hu k
  have hh := pin_bound E (fun k => (F k)ᵀ) (by positivity) hv i x y
  rw [← modal_trans] at hh
  exact hh

end Mesh

end Kondo
