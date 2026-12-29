module

public import Kondo.SpreadRule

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

variable {I J L : Type} [Fintype I] {G H : List I → ℝ} {C : I → I → ℝ}
  {W U : List (I → ℝ)} {x y : I → ℝ} {a b : ℝ} {R : J → I → ℝ} {M : List J}

open Noise

theorem pf_noise {D : L → L → ℝ} (p : J → L) (a : J → ℝ) (K : J → J → ℝ)
    (hd : ∀ x y, D y x = -D x y) (ha : ∀ i, 0 ≤ a i) (Y : List J) :
    Noise.mix p a K Y (pf D) = pf (path p a K D 0) Y := by
  have h := Noise.increase (m := 0) (r := 0) (b := 0) p a K hd (pf_skew hd) Y ha (by
    intro t _ x w _
    have he : Wick.remainder D (pf D) x = 0 := by funext u; simp [remainder,pf_cons]
    rw [he,← Noise.read_apply,map_zero]
    simp)
  rw [zero_mul,pf_nil,one_mul,abs_nonpos_iff,sub_eq_zero] at h
  exact h

theorem mix_pull (p : J → L) (a : J → ℝ) (K : J → J → ℝ) (Y : List J)
    (G : List L → ℝ) :
    Noise.mix p a K Y G = Noise.mix id a K Y (fun w => G (w.map p)) := by
  induction Y using (measure (fun w : List J => w.length)).wf.induction generalizing G with
  | _ Y ih =>
    cases Y with
    | nil => simp
    | cons i Y =>
      rw [Noise.mix_cons,Noise.mix_cons,ih Y (Nat.lt_succ_self _)]
      exact congrArg (_ + ·) (cut_congr fun w hw =>
        ih w (show w.length < (i::Y).length by simp;omega) G)

end Chrono

end Reduction

end Kondo
