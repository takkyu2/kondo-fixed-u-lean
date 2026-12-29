module

public import Kondo.SpreadValue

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

open Kondo.Noise

omit [Fintype I] in
theorem split_bound {K : I → I → ℝ} {r m : ℝ}
    (hk : ∀ w : List I, |pf K w| ≤ b^w.length) (hs : Skew G)
    (Y : List I) (hg : ∀ w : List I, w.length ≤ Y.length → |G w| ≤ m*r^w.length)
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) :
    |Noise.mix id a K Y G| ≤ m * Noise.price b r a Y := by
  induction Y using (measure (fun w : List I => w.length)).wf.induction
      generalizing G m a with
  | _ Y ih =>
    apply close_step (y := G []) (z := pf K Y) (t := b^Y.length)
      _ (by simpa using hg [] (Nat.zero_le _)) (hk Y)
    let Z : I → I → ℝ := fun _ _ => 0
    have hz (x y : I) : Z y x = -Z x y := by simp [Z]
    have hh := Noise.increase (b := b) (m := m) (r := r) id a K hz hs Y ha
    simp only [Z,path_trivial] at hh
    apply hh
    intro t ht x w hw
    have he : Wick.remainder (fun _ _ => 0) G x = fun w => G (x::w) := by
      funext u
      rw [Wick.remainder,Noise.no_cut _ (fun _ _ => rfl),sub_zero]
    rw [he,← price_scale]
    refine ih w (show w.length < Y.length by omega) (hs.tail [x]) ?_
      (fun i => mul_nonneg ht.1 (ha i))
    intro u hu
    exact (hg (x::u) (by simp; omega)).trans_eq (by rw [List.length_cons,pow_succ'];ring)

end Chrono

end Reduction

end Kondo
