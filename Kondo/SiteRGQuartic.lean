module

public import Kondo.PortUpdate
public import Kondo.QuartRoot

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Gas Kondo.Gas.Hub

variable {X L I M : Type} {dt u g : ℝ} {G : List I → ℝ}
  {C : I → I → ℝ} {B : L → L → ℝ} {φ : X → ℝ} {s : List X}
  {x : X} {a b : Fork I} {T : Gas.Field X → I} {f : Obs X}

/-- At covariance with the half-jump subtracted, the centered interaction
is a pure quartic insertion. -/
def quartic (r : ℝ) (a b : Fork I) : WordOp I :=
  LinearMap.id - r • (prependPair a).comp (prependPair b)

def grad4 (C : I → I → ℝ) (z : I) (r : ℝ) (a b : Fork I) : WordOp I :=
  -r • ((hit C z a).comp (prependPair b) + (hit C z b).comp (prependPair a))

variable (C : I → I → ℝ) (z : I) (u : ℝ) (a b : Fork I)

theorem quartic_at (G : List I → ℝ) :
    quartic u a b G = G - u • prependPair a (prependPair b G) := rfl

theorem quartic_skew (h : Skew G) : Skew (quartic u a b G) := by
  intro P Q R
  rw [quartic_at]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h P Q R,
    prependPair_skew (prependPair_skew h b) a P Q R]
  ring

theorem quartic_pair (c : Fork I) (h : Skew G) :
    quartic u a b (prependPair c G) = prependPair c (quartic u a b G) := by
  rw [quartic_at,quartic_at,map_sub,map_smul,pair_prependPair h b c,
    pair_prependPair (prependPair_skew h b) a c]

theorem quartic_hit (c : Fork I) (h : Skew G) :
    quartic u a b (hit C z c G) = hit C z c (quartic u a b G) := by
  rw [quartic_at,quartic_at,map_sub,map_smul,hit_prependPair (prependPair_skew h b),
    hit_prependPair h]

theorem quartic_grad (d e : Fork I) (h : Skew G) :
    quartic u a b (grad4 C z g d e G) = grad4 C z g d e (quartic u a b G) := by
  simp only [grad4,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,
    map_smul,map_add,quartic_hit _ _ _ _ _ _ (prependPair_skew h _),quartic_pair _ _ _ _ h]

end Reduction

end Kondo
