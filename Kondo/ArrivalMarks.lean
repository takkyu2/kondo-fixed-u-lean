module

public import Kondo.ArrivalAnchor

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X V : Type} {π : X → V} {q s r g u dt T h b d e a M β : ℝ}
  {Z : VertexPoly X} {O : X → Dir → VertexPoly X} {z : Dir} {l : List (Token X)}
  {i j : V} {t : V → ℝ} {x : X} {c : Rates X V}

variable [Fintype X] {σ : Spins π} {S R B : Finset V} {f F : Obs X} {α p : Gas.Tag}
  {W : List (Gas.Field X)} {A : Bool → SpinState X} {ξ : Bool → X → ℝ} {y : Bool}
  {P : Finset V → Obs X → Gas.Tag → ℝ → Prop}

theorem ChargedBound.last (h : ChargedBound A σ c r (-1) 1)
    (hu : Majorant A σ r (-1) 1) (k : Stable c π r) (hf : Gas.Good σ ∅ f) (y : Bool)
    (x : Token X) (l : List (Token X)) (w : Gas.Field X) :
    |A y (attach (l++[x]) f) [w]| ≤
      r*4^(l++[x]).length * (c.δ + 2*collision (sitePair π c) (l++[x])) := by
  have hx := charge_attach (k.anchor_step σ (π x.1) (axis x.2)) (hf.first_anchor c x.1 x.2) l
  rw [attach_append,charge_collision]
  refine (h.anchor hu k.pos (axis_ne _) y hx w).trans ?_
  have ht : 0 ≤ visits π (c.D (π x.1)) l := hits_nn (fun _ => k.D0 _ _) _
  have hp := k.δp
  have hr := k.pos
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hr.le
  refine (touched_vol _ _ _).trans_eq ?_
  simp [vol,pow_succ]

variable [Fintype V]

theorem SpinResponse.marks (H : SpinResponse π A O dt g b ξ)
    (k : SpinRates π O dt β g b q s) (hc : SpinCost π O dt g q s c)
    (h₀ : AtBlank A σ (highPrice s) (-1)) (hf : Gas.Good σ ∅ f) (y : Bool) :
    MarkTests (sitePair π c) q s (fun l => A y (attach l.1 f) l.2) := by
  have hu := H.bound k h₀
  constructor
  · intro u he
    have hh := hu y (W:=u.2) (good_attach hf u.1) (sector_one he)
    refine hh.trans ?_
    rw [one_mul,unitCost,mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa [vol] using touched_vol π u.1 ∅)
      (pow_nonneg hc.stable.pos.le _)
  intro l hn w
  obtain ⟨l,x,rfl⟩ : ∃ L x, l = L ++ [x] := by
    cases h : l.reverse with
    | nil => exact (hn (List.reverse_eq_nil_iff.mp h)).elim
    | cons x t => exact ⟨t.reverse,x,by simpa using (congrArg List.reverse h)⟩
  simpa only [hc.scale] using (H.charged k hc hu).last hu hc.stable hf y x l w

end Reduction

end Kondo
