module

public import Kondo.SpreadDuo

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

omit [Fintype I] in
theorem mix_match (K : I → I → ℝ) (W : List I)
    (h : ∀ U : List I, (-1:ℝ)^U.length = (-1:ℝ)^W.length → G U = H U) :
    Noise.mix id (fun _ => 1) K W G = Noise.mix id (fun _ => 1) K W H := by
  induction W using (measure (fun w : List I => w.length)).wf.induction generalizing G H with
  | _ W ih =>
    cases W with
    | nil => simpa using h [] rfl
    | cons i W =>
      rw [Noise.mix_cons,Noise.mix_cons,one_mul,one_mul]
      congr 1
      · exact ih W (Nat.lt_succ_self _) fun u hu => h _ (by simp [pow_succ,hu])
      refine cut_congr fun w hw => ih w (show w.length < (i::W).length by simp;omega)
        (fun v hv => h v ?_)
      rw [hv,List.length_cons,← hw,pow_succ,pow_succ]
      ring

omit [Fintype I] in
theorem mix_even {b r m : ℝ} (K : I → I → ℝ) (Y : List I) (hs : Skew G)
    (hy : (-1:ℝ)^Y.length = 1) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hk : ∀ w : List I, |pf K w| ≤ b^w.length)
    (hg : ∀ w : List I, (-1:ℝ)^w.length = 1 → w.length ≤ Y.length → |G w| ≤ m*r^w.length) :
    |Noise.mix id (fun _ => 1) K Y G| ≤ m * (b+r)^Y.length := by
  let H (u : List I) := if (-1:ℝ)^u.length = 1 then G u else 0
  have hh : Skew H := by
    intro A B U
    simp only [H,List.length_append,add_comm A.length B.length]
    split
    · exact hs A B U
    rw [mul_zero]
  have hb (w : List I) (hw : w.length ≤ Y.length) : |H w| ≤ m*r^w.length := by
    unfold H
    split
    · exact hg _ ‹_› hw
    rw [abs_zero]; positivity
  rw [mix_match (H := H) K Y (fun w hw => (ite_eq_left (hw.trans hy)).symm)]
  simpa [Noise.price,Noise.weight_const] using
    split_bound hk hh Y hb (fun _ => zero_le_one)

end Chrono

end Reduction

end Kondo
