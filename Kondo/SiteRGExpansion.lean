module

public import Kondo.SiteRGMarks
public import Kondo.SiteRGQuartic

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

def sourceData (T : Gas.Field X → I) (dt g : ℝ) (φ : X → ℝ) :
    Gas.Data X Mark I Vertex where
  mark m := m.map Prod.fst
  fork x m := m.map fun p => (T (true,x,flip (axis p.1) p.2), T (false,x,p.2))
  amp x m := match m with
    | none => φ x
    | some (d,b) => dt * (-(g/4) * cross (axis d) (axis d)) * sg (axis d) b

def twin (T : Gas.Field X → I) (x : X) (t : Bool) : Fork I :=
  some (T (true,x,t),T (false,x,t))

def product4 (T : Gas.Field X → I) (r : ℝ) : List X → WordOp I :=
  List.rec (motive := fun _ => WordOp I) LinearMap.id
    (fun x _ P => (quartic r (twin T x true) (twin T x false)).comp P)

def expand (T : Gas.Field X → I) (s : List X) (dt g u : ℝ) (φ : X → ℝ) (C : I → I → ℝ) :
    Gas.State X Mark I := (product4 T (dt*u) s).comp ((sourceData T dt g φ).build C s)

variable (C : I → I → ℝ) (z : I) (T : Gas.Field X → I) (u : ℝ) (s : List X)

theorem product4_nil (G : List I → ℝ) : product4 T u [] G = G := rfl
theorem product4_cons (x : X) (G : List I → ℝ) :
    product4 T u (x::s) G =
      quartic u (twin T x true) (twin T x false) (product4 T u s G) := rfl

theorem product4_skew (h : Skew G) : Skew (product4 T u s G) := by
  induction s with
  | nil => exact h
  | cons x s ih => exact quartic_skew _ _ _ ih

theorem product4_hit (a : Fork I) (h : Skew G) :
    product4 T u s (hit C z a G) = hit C z a (product4 T u s G) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [product4_cons,product4_cons,ih]
    exact quartic_hit _ _ _ _ _ _ (product4_skew T u s h)

theorem product4_pair (a : Fork I) (h : Skew G) :
    product4 T u s (prependPair a G) = prependPair a (product4 T u s G) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [product4_cons,product4_cons,ih]
    exact quartic_pair _ _ _ _ (product4_skew T u s h)

end Reduction

end Kondo
